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
# Checks of the refined client

Run in a checkout with `lean/patches/refined_client.patch` applied. Theorems are kernel-checked; `#eval` lines
execute the refined client and print `@@R <check> <true|false>`.
-/

namespace Refined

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

/-- The pinned group invariants plus uniqueness are the refined invariants plus the initial-share policy. -/
theorem group_invariants_recovered (gs ks : List NamedGroup) :
    ((gs ≠ [] ∧ gs ⊆ supportedGroups) ∧ (ks ≠ [] ∧ ks.Sublist gs)) ∧ gs.Nodup ↔
      ((gs ≠ [] ∧ gs ⊆ supportedGroups ∧ gs.Nodup) ∧ ks.Sublist gs) ∧ ks ≠ [] := by
  constructor
  · rintro ⟨⟨⟨a, b⟩, c, d⟩, e⟩; exact ⟨⟨⟨a, b, e⟩, d⟩, c⟩
  · rintro ⟨⟨⟨a, b, e⟩, d⟩, c⟩; exact ⟨⟨⟨a, b⟩, c, d⟩, e⟩

/-- No refined configuration offers two shares for one group (RFC 9846 §4.3.8). -/
theorem shares_are_unique (c : Config) : c.keyShareGroups.Nodup :=
  c.keyShareGroups_sublist.nodup c.groups_supported.2.2

/-- The empty initial list that §4.3.8 allows, and compatibility mode off, which Appendix E.4 allows. -/
public def general : Config where
  groups := [NamedGroup.x25519]
  keyShareGroups := []
  signatureAlgorithms := [SignatureScheme.ed25519]
  anchors := []
  host := [97]
  groups_supported := by decide
  keyShareGroups_sublist := by decide
  signatureAlgorithms_supported := by decide
  anchors_parse := by simp
  host_length := by decide
  compatibilityMode := false

theorem empty_initial_shares_representable : ∃ c : Config, c.keyShareGroups = [] := ⟨general, rfl⟩

theorem openssl_policy_satisfiable : ∃ c : Config, c.OpenSSLPolicy :=
  ⟨{ general with keyShareGroups := [NamedGroup.x25519], keyShareGroups_sublist := by decide, compatibilityMode := true },
    by simp, rfl⟩

/-- Under the policy, the hello is built exactly as in the pinned source. -/
theorem hello_unchanged_under_policy (cfg : Config) (h : cfg.OpenSSLPolicy) :
    buildClientHello cfg = (do
      let random ← ClientComp.perform (.draw .publicDrbg 32)
      let sessionId ← ClientComp.perform (.draw .publicDrbg 32)
      let keys ← cfg.keyShareGroups.mapM keyShare
      let random ← orInternal (vector32? random)
      let (offer, bytes) ← orInternal (makeOffer cfg random sessionId (keys.map Prod.fst) none)
      return (⟨offer, none, keys⟩, bytes)) := by
  unfold buildClientHello
  rw [h.2]
  rfl

/-- Fragmentation leaves a message within the limit alone, so the pinned flights are unchanged. -/
theorem short_message_unfragmented (m : List UInt8) (h0 : 0 < m.length) (h : m.length ≤ 2 ^ 14) :
    fragments m = [m] := by
  have e : (m.length + 2 ^ 14 - 1) / 2 ^ 14 = 1 := by omega
  unfold fragments
  simp only [Spec.Tlsrecord.maxPlaintextLength]
  rw [e]
  simpa [List.range_succ] using List.take_of_length_le h

/-- Every fragment respects the limit. -/
theorem fragments_within_limit (m f : List UInt8) (h : f ∈ fragments m) : f.length ≤ 2 ^ 14 := by
  simp only [fragments, List.mem_map] at h
  obtain ⟨_, _, rfl⟩ := h
  exact List.length_take_le _ _

meta def report (name : String) (ok : Bool) : IO Unit := IO.println s!"@@R {name} {ok}"
meta def start (cfg : Config) : State := { cfg, rng := Rng.empty }

/-- The general client sends an empty list and no session ID, takes the server's retry, and answers with one share
and no change_cipher_spec. -/
meta def generalRun (general : Config) : Option (List UInt8 × List UInt8 × Result) := do
  let (a, _) ← call 7 (start general) .connect
  let retry := serverHello helloRetryRequestRandom.toList [] [0x13, 1] (v13 ++ ext! ExtensionType.key_share [0, 29])
  let (b, _) ← call 7 a (.bioWrite retry)
  let (c, r) ← call 7 b .connect
  return (out a, (out c).drop (out a).length, r)

/-- Whether the hello has a key_share extension that starts with these bytes. -/
meta def hasShares (start : List UInt8) : List UInt8 → Bool
  | [] => false
  | b :: rest => ([0, 51] ++ start).isPrefixOf (b :: rest) || hasShares start rest

#eval report "empty_share_list_on_the_wire" ((generalRun general).any fun r => hasShares [0, 2, 0, 0] r.1)
#eval report "empty_session_id_without_compatibility_mode" ((generalRun general).any fun r => sidOf r.1 == [])
#eval report "retry_answered_with_one_share" ((generalRun general).any fun r => hasShares [0, 38, 0, 36, 0, 29, 0, 32] r.2.1)
#eval report "no_change_cipher_spec_without_compatibility_mode"
  ((generalRun general).any fun r => (recordsOf 9 r.2.1).map Prod.fst == [22])

/-- A long but legal list of signature schemes. Repetition is not prohibited by §4.3.3. -/
public def longSchemes (n : Nat) : Config where
  groups := [NamedGroup.x25519]
  keyShareGroups := [NamedGroup.x25519]
  signatureAlgorithms := SignatureScheme.ed25519 :: List.replicate n SignatureScheme.ed25519
  anchors := []
  host := [97]
  groups_supported := by decide
  keyShareGroups_sublist := by decide
  signatureAlgorithms_supported := ⟨by simp, by
    intro g h
    have : g = SignatureScheme.ed25519 := by
      rcases List.mem_cons.mp h with h | h
      · exact h
      · exact (List.mem_replicate.mp h).2
    subst this; decide⟩
  anchors_parse := by simp
  host_length := by decide

#eval report "long_hello_is_fragmented" <| match call 7 (start (longSchemes 9000)) .connect with
  | some (st, _) =>
    let r := recordsOf 9 (out st)
    r.length == 2 && r.all fun (t, n) => t == 22 && n ≤ 16384 && 0 < n
  | none => false

#print axioms group_invariants_recovered
#print axioms shares_are_unique
#print axioms hello_unchanged_under_policy
#print axioms short_message_unfragmented
#print axioms fragments_within_limit

end Refined
