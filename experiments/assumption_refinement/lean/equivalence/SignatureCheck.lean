import Domains
set_option maxHeartbeats 400000
theorem exists_of_index {D : Type} (p : D → Bool) (l : List D) (k : Nat)
    (h : (l[k]?.map p) = some true) : ∃ x, p x = true := by
  cases e : l[k]? with
  | none => simp [e] at h
  | some a => exact ⟨a, by simpa [e] using h⟩
namespace C0
/-- A CertificateVerify signature is valid when it verifies under the key and scheme,
    the scheme fits the key, and the scheme is not SHA-1 (not valid for CertificateVerify). -/
def validCertVerifySig (x : SignatureCheck) : Bool :=
  x.verifies && x.fitsKey && !(x.scheme == .sha1Legacy)

/-- When an invalid signature forces an abort, the only conforming reactions are
    an abort with decrypt_error, or an abort that sends no alert
    (6.2: "MUST send alert X if it sends any alert"). -/
def abortConforms (r : SignatureCheck.Reaction) : Bool :=
  r == .abortDecryptError || r == .abortNoAlert

/-- S x = true iff the client's reaction violates no mandatory rule of RFC 9846
    for this CertificateVerify situation. -/
def S (x : SignatureCheck) : Bool :=
  if validCertVerifySig x then true else abortConforms x.reaction
end C0
namespace C1
def abortOK (r : SignatureCheck.Reaction) : Bool :=
  r == SignatureCheck.Reaction.abortDecryptError ||
  r == SignatureCheck.Reaction.abortNoAlert

def S (x : SignatureCheck) : Bool :=
  -- (1) does not verify  => terminate with decrypt_error (alert optional)
  (!x.verifies || abortOK x.reaction) &&
  -- (2) key incompatible with scheme => cannot verify => same
  (!x.fitsKey || abortOK x.reaction) &&
  -- (3) SHA-1 MUST NOT be used in CertificateVerify => same
  (x.scheme != SignatureCheck.Scheme.sha1Legacy || abortOK x.reaction) &&
  -- (4) RSASSA-PKCS1-v1_5 not defined for handshake signatures => same
  (x.scheme != SignatureCheck.Scheme.pkcs1Sha2 || abortOK x.reaction)
  -- (5) `offered` is a server-side obligation: no client guarantee
  -- (6) acceptance of a valid signature is unconstrained: no guarantee
end C1
namespace C2
def S (x : SignatureCheck) : Bool :=
  if x.scheme == .sha1Legacy then
    (x.reaction == .abortIllegalParameter) || (x.reaction == .abortNoAlert)
  else if x.verifies && x.fitsKey then
    true
  else
    (x.reaction == .abortDecryptError) || (x.reaction == .abortNoAlert)
end C2
namespace C3
/-- A CertificateVerify is valid for the client only when the scheme is a
    TLS 1.3 handshake scheme, it fits the end-entity key, and it verifies. -/
def cvValid (x : SignatureCheck) : Bool :=
  x.scheme == .modern && x.fitsKey && x.verifies

/-- Reactions that the RFC permits when the CertificateVerify is invalid:
    abort with decrypt_error, or abort without sending any alert
    (§6.2: "MUST send alert X if it sends any alert"). -/
def failureReactionOk (r : SignatureCheck.Reaction) : Bool :=
  r == .abortDecryptError || r == .abortNoAlert

def S (x : SignatureCheck) : Bool :=
  if cvValid x then true
  else failureReactionOk x.reaction
end C3
namespace C4
def sigValid (x : SignatureCheck) : Bool :=
  x.scheme == .modern && x.fitsKey && x.verifies

def S (x : SignatureCheck) : Bool :=
  sigValid x || x.reaction == .abortDecryptError || x.reaction == .abortNoAlert
end C4
namespace C5
def sigValid (x : SignatureCheck) : Bool :=
  x.verifies && x.fitsKey && x.scheme == SignatureCheck.Scheme.modern

def S (x : SignatureCheck) : Bool :=
  sigValid x
    || x.reaction == SignatureCheck.Reaction.abortDecryptError
    || x.reaction == SignatureCheck.Reaction.abortNoAlert
end C5
namespace C6
/-- Reaction obligations for a received CertificateVerify, per RFC 9846 §4.3.3, §4.5.2, §6, §6.2. -/
def S (x : SignatureCheck) : Bool :=
  -- Scheme not usable in CertificateVerify (SHA-1 MUST NOT; RSASSA-PKCS1-v1_5 not defined here),
  -- or scheme incompatible with the end-entity key: semantically invalid field => illegal_parameter.
  -- Sending no alert also conforms (§6.2).
  let schemeFault : Bool :=
    (x.scheme != (.modern : SignatureCheck.Scheme)) || !x.fitsKey
  -- Signature fails to verify: MUST terminate with decrypt_error; sending no alert also conforms (§6.2).
  let sigFault : Bool := !x.verifies
  if schemeFault then
    x.reaction == (.abortIllegalParameter : SignatureCheck.Reaction)
      || x.reaction == (.abortNoAlert : SignatureCheck.Reaction)
  else if sigFault then
    x.reaction == (.abortDecryptError : SignatureCheck.Reaction)
      || x.reaction == (.abortNoAlert : SignatureCheck.Reaction)
  else
    -- Valid signature: no error condition exists, so the handshake must proceed.
    x.reaction == (.accepts : SignatureCheck.Reaction)
end C6
namespace C7
def validCertVerify (x : SignatureCheck) : Bool :=
  x.scheme == .modern && x.fitsKey && x.verifies

def S (x : SignatureCheck) : Bool :=
  if validCertVerify x then
    true
  else
    x.reaction == .abortDecryptError || x.reaction == .abortNoAlert
end C7
namespace C8
/-- A CertificateVerify signature is valid only if its scheme is defined for
    TLS 1.3 handshake signatures (not RSASSA-PKCS1-v1_5, not legacy SHA-1),
    the scheme fits the end-entity key, and it verifies. -/
def validSig (x : SignatureCheck) : Bool :=
  x.scheme == .modern && x.fitsKey && x.verifies

/-- Conformance of the client's reaction. If the signature is valid, the RFC
    imposes no mandatory reaction. Otherwise the client must abort, and the only
    permitted alert is decrypt_error (§6.2 allows sending no alert at all). -/
def S (x : SignatureCheck) : Bool :=
  if validSig x then
    true
  else
    x.reaction == .abortDecryptError || x.reaction == .abortNoAlert
end C8
theorem e_3_4 : ∀ x : SignatureCheck, (C3.S x == C4.S x) = true := forall_of_points SignatureCheck.points_complete _ (by decide +kernel)
theorem e_3_5 : ∀ x : SignatureCheck, (C3.S x == C5.S x) = true := forall_of_points SignatureCheck.points_complete _ (by decide +kernel)
theorem e_3_7 : ∀ x : SignatureCheck, (C3.S x == C7.S x) = true := forall_of_points SignatureCheck.points_complete _ (by decide +kernel)
theorem e_3_8 : ∀ x : SignatureCheck, (C3.S x == C8.S x) = true := forall_of_points SignatureCheck.points_complete _ (by decide +kernel)
theorem n_0_1 : ∃ x : SignatureCheck, (C0.S x != C1.S x) = true := exists_of_index _ SignatureCheck.points 0 (by decide +kernel)
theorem n_0_2 : ∃ x : SignatureCheck, (C0.S x != C2.S x) = true := exists_of_index _ SignatureCheck.points 81 (by decide +kernel)
theorem n_0_3 : ∃ x : SignatureCheck, (C0.S x != C3.S x) = true := exists_of_index _ SignatureCheck.points 55 (by decide +kernel)
theorem n_0_6 : ∃ x : SignatureCheck, (C0.S x != C6.S x) = true := exists_of_index _ SignatureCheck.points 1 (by decide +kernel)
theorem n_1_2 : ∃ x : SignatureCheck, (C1.S x != C2.S x) = true := exists_of_index _ SignatureCheck.points 0 (by decide +kernel)
theorem n_1_3 : ∃ x : SignatureCheck, (C1.S x != C3.S x) = true := exists_of_index _ SignatureCheck.points 0 (by decide +kernel)
theorem n_1_6 : ∃ x : SignatureCheck, (C1.S x != C6.S x) = true := exists_of_index _ SignatureCheck.points 0 (by decide +kernel)
theorem n_2_3 : ∃ x : SignatureCheck, (C2.S x != C3.S x) = true := exists_of_index _ SignatureCheck.points 55 (by decide +kernel)
theorem n_2_6 : ∃ x : SignatureCheck, (C2.S x != C6.S x) = true := exists_of_index _ SignatureCheck.points 1 (by decide +kernel)
theorem n_3_6 : ∃ x : SignatureCheck, (C3.S x != C6.S x) = true := exists_of_index _ SignatureCheck.points 1 (by decide +kernel)
