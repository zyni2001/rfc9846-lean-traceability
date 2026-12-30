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
open Spec Spec.TlsConn Spec.Tlsext Spec.TlsClient
public def cfg : Config :=
  ⟨[NamedGroup.x25519], [NamedGroup.x25519], [SignatureScheme.ed25519], [], [97],
    by decide, by decide, by decide, by simp, by decide⟩
meta def drawn {α : Type} : Nat → ClientComp α → Option α
  | _, .pure a => some a
  | n, .action (.draw _ k) next => drawn (n + 1) (next (List.replicate k (UInt8.ofNat (n + 1))))
  | _, _ => none
meta def alert {α : Type} : Except AlertDescription α → Option Nat
  | .ok _ => none | .error a => some a.toNat
meta def body (h : Hello) (tail : List UInt8) : List UInt8 :=
  Codec.encode ProtocolVersion.tls1_2 ++ List.replicate 32 5 ++ [32] ++ h.first.legacy_session_id.items ++ [0x13, 1, 0] ++ tail
#eval match drawn 0 (buildClientHello cfg) with
  | some (h, _) => do
    -- U10: no extension block at all, then an empty one; what the reader says, then what the next check says
    for (name, tail) in [("absent", []), ("empty", [0, 0])] do
      match readHello h (body h tail) with
      | .error a => IO.println s!"U10 {name}: reader alert {a.toNat}"
      | .ok f =>
        let next := match checkServerHello h.first none true f with
          | .ok _ => "accepted" | .error (.alert a _) => s!"alert {a.toNat}" | .error _ => "silent"
        IO.println s!"U10 {name}: reader accepts, checkServerHello: {next}"
  | none => IO.println "no hello"
-- U11: an extension the client did not request, in a message where it is and is not allowed
#eval s!"U11 unrequested ALPN in EncryptedExtensions (right place): {alert (readExtensions [] .encrypted_extensions ((extension 16 [0,3,2,104,50]).toList.flatMap Codec.encode))}"
#eval s!"U11 unrequested status_request in EncryptedExtensions (wrong place): {alert (readExtensions [] .encrypted_extensions ((extension 5 []).toList.flatMap Codec.encode))}"
-- N4: a server Finished of a given length, all bytes wrong
#eval match drawn 0 (buildClientHello cfg) with
  | some (h, _) => do
    let s : Session := { offer := h.first, suite := Spec.Tls13.aes128GcmSha256, sharedSecret := List.replicate 32 1, helloTranscript := [] }
    for n in [31, 32, 33] do
      match (Codec.decodeExact (α := Handshake) ([20, 0, 0, UInt8.ofNat n] ++ List.replicate n 9)) with
      | some m => IO.println s!"N4 Finished with {n} wrong bytes: alert {alert (verifyServerFinished s m)}"
      | none => IO.println "undecodable"
  | none => IO.println "no hello"
