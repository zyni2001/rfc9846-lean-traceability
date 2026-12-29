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
# Checks of the discovered restrictions against the pinned Axiom model

`theorem` statements are checked by the Lean kernel. `#eval` lines run Axiom's own functions and print
`@@<finding> <check> <true|false>`; they are executed evidence, not proofs. No finding is a claim about the
OpenSSL binary: every statement concerns the specification and the inputs its types admit.
-/

namespace Findings

open Spec Spec.TlsConn Spec.Tlsext Spec.TlsClient

/-! ## U1: repeated groups -/

/-- `Config` admits a repeated group in both lists. -/
public def repeated : Config :=
  ⟨[NamedGroup.x25519, NamedGroup.x25519], [NamedGroup.x25519, NamedGroup.x25519], [SignatureScheme.ed25519], [], [97],
    by decide, by decide, by decide, by simp, by decide⟩

theorem config_admits_repeated_groups : ∃ c : Config, ¬ c.groups.Nodup ∧ ¬ c.keyShareGroups.Nodup :=
  ⟨repeated, by decide, by decide⟩

/-- Any list of supported groups is admitted, however long. -/
public def long (n : Nat) : Config where
  groups := NamedGroup.x25519 :: List.replicate n NamedGroup.x25519
  keyShareGroups := [NamedGroup.x25519]
  signatureAlgorithms := [SignatureScheme.ed25519]
  anchors := []
  host := [97]
  groups_supported := ⟨by simp, by
    intro g h
    have : g = NamedGroup.x25519 := by
      rcases List.mem_cons.mp h with h | h
      · exact h
      · exact (List.mem_replicate.mp h).2
    subst this; decide⟩
  keyShareGroups_sublist := ⟨by simp, by simp⟩
  signatureAlgorithms_supported := by decide
  anchors_parse := by simp
  host_length := by decide

/-- The two list invariants say exactly this about the groups; uniqueness is not part of it. -/
theorem group_lists_characterized (gs ks : List NamedGroup) :
    (∃ c : Config, c.groups = gs ∧ c.keyShareGroups = ks) ↔
      (gs ≠ [] ∧ gs ⊆ supportedGroups) ∧ (ks ≠ [] ∧ ks.Sublist gs) := by
  constructor
  · rintro ⟨c, rfl, rfl⟩
    exact ⟨c.groups_supported, c.keyShareGroups_sublist⟩
  · rintro ⟨h, k⟩
    exact ⟨⟨gs, ks, [SignatureScheme.ed25519], [], [97], h, k, by decide, by simp, by decide⟩, rfl, rfl⟩

/-! ## M1 (found by reading, not by the tool): a configuration under which no CertificateVerify is acceptable -/

public def pkcs1Only : Config :=
  ⟨[NamedGroup.x25519], [NamedGroup.x25519], [SignatureScheme.rsa_pkcs1_sha256], [], [97],
    by decide, by decide, by decide, by simp, by decide⟩

theorem pkcs1_only_accepts_no_signature :
    ∀ s ∈ pkcs1Only.signatureAlgorithms, schemeIsLegalInCertificateVerify s = false := by decide

/-! ## U6: check order in a protected record header -/

/-- A wrong record version hides an oversized length: the alert is decode_error, not record_overflow. -/
theorem version_hides_overflow :
    Spec.Tlsrecord.headerAlert [ContentType.application_data] ⟨ContentType.application_data, 0x0301, 0xFFFF⟩ =
      some AlertDescription.decode_error := by decide

/-! ## Executed checks -/

meta def start (c : Config) : State := { cfg := c, rng := Rng.empty }

/-- One library call with fixed clock and randomness. -/
meta def call (st : State) (c : Call) : Option (State × Result) :=
  let answers : Answers
    | .clock => fun _ => 0
    | .randomByte => fun _ => 7
  match HostComp.run answers (step #v[0, 0, 0, 0] st c) with
  | .done r => some r
  | _ => none

meta def out (st : State) : List UInt8 := st.transport.output

meta def after (st : State) (cs : List Call) : Option (State × Result) :=
  cs.foldl (fun r c => r.bind fun (s, _) => call s c) (some (st, .ret 0))

meta def report (name : String) (ok : Bool) : IO Unit := IO.println s!"@@{name} {ok}"

/-- The payload length field of the first output record. -/
meta def firstRecord (st : State) : Nat × Nat :=
  match out st with
  | _ :: _ :: _ :: a :: b :: rest => (a.toNat * 256 + b.toNat, rest.length)
  | _ => (0, 0)

meta def drawn {α : Type} : Nat → ClientComp α → Option α
  | _, .pure a => some a
  | n, .action (.draw _ k) next => drawn (n + 1) (next (List.replicate k (UInt8.ofNat (n + 1))))
  | _, _ => none

#eval report "U1 repeated_groups_reach_the_wire" <| match drawn 0 (buildClientHello repeated) with
  | some (h, _) => offeredGroups h.first == repeated.groups &&
      (offeredShares h.first).map (·.group) == [NamedGroup.x25519, NamedGroup.x25519]
  | none => false

#eval report "U1 connect_sends_the_repeated_shares" <| match call (start repeated) .connect with
  | some (st, _) => !(out st).isEmpty
  | none => false

#eval report "U2 initial_hello_exceeds_plaintext_limit" <| match call (start (long 9000)) .connect with
  | some (st, _) => let (len, rest) := firstRecord st; 16384 < len && len == rest
  | none => false

#eval report "U3 shutdown_before_handshake_fails_without_output" <|
  match call (start pkcs1Only) .shutdown, after (start pkcs1Only) [.connect] with
  | some (a, r), some (c, _) => (r == .ret (-1)) && (out a).isEmpty &&
      (match call c .shutdown with
        | some (d, r) => r == .ret (-1) && out d == out c
        | none => false)
  | _, _ => false

-- A first server record with major version 2 closes the connection without an alert.
#eval report "U4 bad_first_record_version_is_silent" <|
  match after (start pkcs1Only) [.connect], after (start pkcs1Only) [.connect, .bioWrite [22, 2, 0, 0, 1, 0], .connect] with
  | some (a, _), some (b, r) => r == .ret (-1) && out a == out b
  | _, _ => false

#eval report "U5 repeated_unknown_extension_in_certificate_request" <|
  let one := (extension 0xFFAA []).toList
  let two := (one ++ one).flatMap Codec.encode
  !one.isEmpty && (readExtensions [] .certificate_request two).toBool &&
    (readExtensions [] .new_session_ticket two).toBool

#eval report "U5 repeated_known_extension_is_rejected" <|
  let one := (extension ExtensionType.signature_algorithms [0, 2, 8, 7]).toList
  !one.isEmpty && !(readExtensions [] .certificate_request ((one ++ one).flatMap Codec.encode)).toBool

#eval report "U7 long_session_id_echo_is_illegal_parameter" <| match drawn 0 (buildClientHello repeated) with
  | some (h, _) =>
    let body := Codec.encode ProtocolVersion.tls1_2 ++ List.replicate 32 5 ++ [33] ++ List.replicate 33 1 ++ [0x13, 1, 0, 0, 0]
    match readHello h body with
    | .error a => a == AlertDescription.illegal_parameter
    | .ok _ => false
  | none => false

#eval report "U8 missing_version_reported_after_key_share" <| match drawn 0 (buildClientHello repeated) with
  | some (h, _) =>
    let f : HelloFields := ⟨ProtocolVersion.tls1_2, helloRetryRequestRandom, h.first.legacy_session_id.items,
      CipherSuite.TLS_AES_128_GCM_SHA256, 0, (extension ExtensionType.key_share (Codec.encode NamedGroup.x25519)).toList⟩
    match checkRetryFields h.first none f with
    | .error a => a == AlertDescription.illegal_parameter
    | .ok _ => false
  | none => false

#eval report "U9 fragments_are_cut_only_at_the_maximum" <|
  (fragments (List.replicate 40000 1)).map List.length == [16384, 16384, 7232]

#print axioms config_admits_repeated_groups
#print axioms group_lists_characterized
#print axioms pkcs1_only_accepts_no_signature
#print axioms version_hides_overflow

end Findings
