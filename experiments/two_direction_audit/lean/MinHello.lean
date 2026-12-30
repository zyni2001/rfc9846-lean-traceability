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
/-- n + 1 copies of X25519MLKEM768 in both lists: every list invariant of `Config` holds. -/
public def many (n : Nat) : Config where
  groups := NamedGroup.X25519MLKEM768 :: List.replicate n NamedGroup.X25519MLKEM768
  keyShareGroups := NamedGroup.X25519MLKEM768 :: List.replicate n NamedGroup.X25519MLKEM768
  signatureAlgorithms := [SignatureScheme.ed25519]
  anchors := []
  host := [97]
  groups_supported := ⟨by simp, by
    intro g h
    have : g = NamedGroup.X25519MLKEM768 := by
      rcases List.mem_cons.mp h with h | h
      · exact h
      · exact (List.mem_replicate.mp h).2
    subst this; decide⟩
  keyShareGroups_sublist := ⟨by simp, List.Sublist.refl _⟩
  signatureAlgorithms_supported := by decide
  anchors_parse := by simp
  host_length := by decide
meta def firstLength (c : Config) : Option (Nat × Nat) :=
  let answers : Answers
    | .clock => fun _ => 0
    | .randomByte => fun _ => 7
  match HostComp.run answers (step #v[0, 0, 0, 0] { cfg := c, rng := Rng.empty } .connect) with
  | .done (st, _) => match st.transport.output with
    | _ :: _ :: _ :: a :: b :: rest => some (a.toNat * 256 + b.toNat, rest.length)
    | _ => none
  | _ => none
#eval do
  for n in [0, 11, 12, 13] do
    IO.println s!"{n + 1} copies: record length field and payload {firstLength (many n)}"
