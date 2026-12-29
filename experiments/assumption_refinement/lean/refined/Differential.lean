module
public import tls.Connection
public meta import tls.Connection
import all tls.Alerts
import all tls.Client
import all tls.ClientComp
import all tls.Config
import all tls.Connection
import all tls.Connection.Driver
import all tls.Connection.State
import all tls.KeySchedule
import all tls.Messages
import all tls.Messages.Authentication
import all tls.Messages.ClientHello
import all tls.Messages.Extensions
import all tls.Messages.HelloChecks
import all tls.Messages.KeyExchange
import all tls.Messages.Session
import all tls.Messages.Validation
import all tls.Records.Input
import all tls.Records.Keys
import all tls.Records.Output
import all tls.Records.Protection
import all tls.Wire
import all tls.Wire.Presentation

/-!
# Differential run of the pinned and the refined client

The same file runs in both checkouts. Every configuration satisfies the OpenSSL policy and repeats no group. The
printed lines are complete outputs, so equal logs mean equal bytes and results on these scenarios.
A completed handshake is not covered, because it needs a server signature.
-/

namespace Differential

open Spec Spec.TlsConn Spec.Tlsext Spec.TlsClient

meta def call (fill : UInt8) (st : State) (c : Call) : Option (State × Result) :=
  let answers : Answers
    | .clock => fun _ => 0
    | .randomByte => fun _ => fill
  match HostComp.run answers (step #v[0, 0, 0, 0] st c) with
  | .done r => some r
  | _ => none

meta def out (st : State) : List UInt8 := st.transport.output

/-- Plaintext records of an output stream as (type, length). -/
meta def recordsOf : Nat → List UInt8 → List (Nat × Nat)
  | n + 1, t :: _ :: _ :: a :: b :: rest =>
    let len := a.toNat * 256 + b.toNat
    (t.toNat, len) :: recordsOf n (rest.drop len)
  | _, _ => []

meta def ext! (t : ExtensionType) (d : List UInt8) : List UInt8 := ((extension t d).toList).flatMap Codec.encode

/-- A plaintext handshake record that holds one hello from the server. -/
meta def serverHello (random sid suite : List UInt8) (exts : List UInt8) : List UInt8 :=
  let u16 (n : Nat) : List UInt8 := [UInt8.ofNat (n / 256), UInt8.ofNat n]
  let body := [3, 3] ++ random ++ [UInt8.ofNat sid.length] ++ sid ++ suite ++ [0] ++ u16 exts.length ++ exts
  let message := [2, 0] ++ u16 body.length ++ body
  [22, 3, 3] ++ u16 message.length ++ message

/-- The legacy_session_id of a ClientHello record. -/
meta def sidOf (bytes : List UInt8) : List UInt8 :=
  let rest := bytes.drop 43
  (rest.drop 1).take (rest.headD 0).toNat

meta def v13 : List UInt8 := ext! ExtensionType.supported_versions [3, 4]
meta def cookie : List UInt8 := ext! ExtensionType.cookie [0, 1, 7]

meta def configs : List Config := [
  { groups := supportedGroups, keyShareGroups := [NamedGroup.X25519MLKEM768], signatureAlgorithms := supportedSignatureAlgorithms,
    anchors := [], host := [97], groups_supported := by decide, keyShareGroups_sublist := by decide,
    signatureAlgorithms_supported := by decide, anchors_parse := by simp, host_length := by decide },
  { groups := supportedGroups, keyShareGroups := [NamedGroup.x25519], signatureAlgorithms := supportedSignatureAlgorithms,
    anchors := [], host := [97, 46, 98], groups_supported := by decide, keyShareGroups_sublist := by decide,
    signatureAlgorithms_supported := by decide, anchors_parse := by simp, host_length := by decide },
  { groups := [NamedGroup.x25519], keyShareGroups := [NamedGroup.x25519], signatureAlgorithms := [SignatureScheme.ed25519],
    anchors := [], host := [97], groups_supported := by decide, keyShareGroups_sublist := by decide,
    signatureAlgorithms_supported := by decide, anchors_parse := by simp, host_length := by decide } ]

/-- Server inputs after the first ClientHello, given its session ID. -/
meta def inputs (sid : List UInt8) : List (String × List (List UInt8)) :=
  let hrr := helloRetryRequestRandom.toList
  let retry := serverHello hrr sid [0x13, 1] (v13 ++ cookie)
  let hello (sid suite exts) := serverHello (List.replicate 32 5) sid suite exts
  let share := ext! ExtensionType.key_share ([0, 29, 0, 32, 9] ++ List.replicate 31 0)
  [ ("nothing", []), ("garbage", [[1, 2, 3, 4, 5, 6]]), ("bad version", [[22, 2, 0, 0, 1, 0]]),
    ("alert", [[21, 3, 3, 0, 2, 2, 40]]), ("early ccs", [[20, 3, 3, 0, 1, 1]]),
    ("retry with cookie", [retry]), ("retry, then ccs", [retry, [20, 3, 3, 0, 1, 1]]), ("two retries", [retry, retry]),
    ("retry without change", [serverHello hrr sid [0x13, 1] v13]),
    ("retry for x25519", [serverHello hrr sid [0x13, 1] (v13 ++ ext! ExtensionType.key_share [0, 29])]),
    ("retry for hybrid", [serverHello hrr sid [0x13, 1] (v13 ++ ext! ExtensionType.key_share [0x11, 0xEC])]),
    ("server hello", [hello sid [0x13, 1] (v13 ++ share)]), ("wrong echo", [hello [1] [0x13, 1] (v13 ++ share)]),
    ("unoffered suite", [hello sid [0x13, 4] (v13 ++ share)]), ("no version", [hello sid [0x13, 1] share]),
    ("retry, then hello", [retry, hello sid [0x13, 1] (v13 ++ share)]) ]

meta def scenario (first : Option (State × Result)) (fill : UInt8) (feed : List (List UInt8)) : String :=
  let calls : List Call := feed.flatMap (fun b => [.bioWrite b, .connect]) ++ [.getError (-1), .shutdown, .readEx 4, .writeEx [1]]
  let run := calls.foldl (fun (acc : Option State × List Result) c =>
    match acc.1.bind (call fill · c) with
    | some (st, r) => (some st, r :: acc.2)
    | none => (none, acc.2)) (first.map Prod.fst, (first.map Prod.snd).toList)
  s!"{repr run.2} {(run.1.map out).getD []}"

#eval do
  let mut n := 0
  for cfg in configs do
    for fill in [(0 : UInt8), 7] do
      let first := call fill { cfg, rng := Rng.empty } .connect
      let sid := match first with
        | some (st, _) => sidOf (out st)
        | none => []
      for (name, feed) in inputs sid do
        IO.println s!"@@{n} {name}: {(scenario first fill feed).replace "\n" " "}"
        n := n + 1

end Differential
