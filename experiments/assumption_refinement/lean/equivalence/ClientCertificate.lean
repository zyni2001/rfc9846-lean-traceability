import Domains
set_option maxHeartbeats 400000
theorem exists_of_index {D : Type} (p : D → Bool) (l : List D) (k : Nat)
    (h : (l[k]?.map p) = some true) : ∃ x, p x = true := by
  cases e : l[k]? with
  | none => simp [e] at h
  | some a => exact ⟨a, by simpa [e] using h⟩
namespace C0
def S (x : ClientCertificate) : Bool :=
  let sentCert : Bool := x.certificate != ClientCertificate.Certificate.omitted
  let certRule : Bool := x.requested == sentCert
  let emptyRule : Bool :=
    !(x.requested && !x.suitable) || (x.certificate == ClientCertificate.Certificate.emptyList)
  let cvRule : Bool :=
    x.sendsCertificateVerify == (x.certificate == ClientCertificate.Certificate.nonEmptyList)
  let finRule : Bool := x.sendsFinished
  certRule && emptyRule && cvRule && finRule
end C0
namespace C1
def rfcImp (p q : Bool) : Bool := !p || q

def S (x : ClientCertificate) : Bool :=
  rfcImp x.requested (!(x.certificate == ClientCertificate.Certificate.omitted)) &&
  rfcImp (!x.requested) (x.certificate == ClientCertificate.Certificate.omitted) &&
  rfcImp (x.requested && !x.suitable)
    (x.certificate == ClientCertificate.Certificate.emptyList) &&
  rfcImp (x.certificate == ClientCertificate.Certificate.nonEmptyList)
    x.sendsCertificateVerify &&
  rfcImp x.sendsCertificateVerify
    (x.certificate == ClientCertificate.Certificate.nonEmptyList) &&
  x.sendsFinished
end C1
namespace C2
-- Rule 1 (4.5.1): MUST send Certificate iff the server sent a CertificateRequest.
def certificatePresenceRule (x : ClientCertificate) : Bool :=
  x.requested == (x.certificate != ClientCertificate.Certificate.omitted)

-- Rules 3 and 4 (4.5.2): CertificateVerify is sent exactly when the
-- Certificate message is non-empty. Sending it is mandatory for a non-empty
-- chain (3), and it may not follow an omitted or empty Certificate (4).
def certificateVerifyRule (x : ClientCertificate) : Bool :=
  x.sendsCertificateVerify == (x.certificate == ClientCertificate.Certificate.nonEmptyList)

-- Rule 5 (4.5.1): Finished MUST be sent regardless of the Certificate message.
def finishedRule (x : ClientCertificate) : Bool :=
  x.sendsFinished

-- Rule 2 (4.5.1 with the 4.5.1.2 exception) places no constraint on the
-- Certificate content beyond rule 1. With no suitable certificate, the
-- client may send an empty list (anonymous) or a fallback chain, so
-- `suitable` does not appear in the formula.
def S (x : ClientCertificate) : Bool :=
  certificatePresenceRule x && certificateVerifyRule x && finishedRule x
end C2
namespace C3
def S (x : ClientCertificate) : Bool :=
  let sentCert := !(x.certificate == ClientCertificate.Certificate.omitted)
  let isEmpty := x.certificate == ClientCertificate.Certificate.emptyList
  let isNonEmpty := x.certificate == ClientCertificate.Certificate.nonEmptyList
  -- Certificate is sent iff the server requested it
  (x.requested == sentCert) &&
  -- requested but unsuitable: the Certificate must be empty
  (!(x.requested && !x.suitable) || isEmpty) &&
  -- CertificateVerify is sent iff the Certificate is non-empty
  (x.sendsCertificateVerify == isNonEmpty) &&
  -- Finished MUST always be sent
  x.sendsFinished
end C3
namespace C4
def S (x : ClientCertificate) : Bool :=
  -- §4.5.1: Certificate is sent iff the server requested it.
  -- If requested, it is not omitted; with no suitable certificate it must be empty.
  let certOK : Bool :=
    if x.requested then
      (x.certificate != .omitted) && (x.suitable || x.certificate == .emptyList)
    else
      x.certificate == .omitted
  -- §4.5.2: CertificateVerify is sent exactly when the Certificate list is non-empty.
  let cvOK : Bool :=
    x.sendsCertificateVerify == (x.certificate == .nonEmptyList)
  -- §4.5.1: Finished MUST always be sent.
  let finOK : Bool := x.sendsFinished
  certOK && cvOK && finOK
end C4
namespace C5
def certificateOk (x : ClientCertificate) : Bool :=
  if x.requested then
    if x.suitable then
      !(x.certificate == ClientCertificate.Certificate.omitted)
    else
      x.certificate == ClientCertificate.Certificate.emptyList
  else
    x.certificate == ClientCertificate.Certificate.omitted

def verifyOk (x : ClientCertificate) : Bool :=
  (x.certificate == ClientCertificate.Certificate.nonEmptyList) == x.sendsCertificateVerify

def S (x : ClientCertificate) : Bool :=
  certificateOk x && verifyOk x && x.sendsFinished
end C5
namespace C6
def S (x : ClientCertificate) : Bool :=
  -- 4.5.1: Certificate is sent if and only if the server requested it
  (x.requested == (x.certificate != .omitted)) &&
  -- 4.5.1: requested but no suitable certificate => empty certificate_list
  (!(x.requested && !x.suitable) || x.certificate == .emptyList) &&
  -- 4.5.2: CertificateVerify MUST be sent when the Certificate is non-empty,
  -- and it cannot be sent without a non-empty end-entity certificate
  (x.sendsCertificateVerify == (x.certificate == .nonEmptyList)) &&
  -- 4.5.1: Finished MUST be sent regardless of whether Certificate is empty
  x.sendsFinished
end C6
namespace C7
-- Certificate message rule (Section 4.5.1): sent iff requested; if requested
-- without a suitable certificate, it MUST be empty; with a suitable
-- certificate, a non-empty list is permitted, and so is an empty one
-- (the anonymous-continuation MAY in Section 4.5.1.2).
def clientCertificateMessageAllowed (x : ClientCertificate) : Bool :=
  if x.requested then
    x.certificate != .omitted && (x.suitable || x.certificate == .emptyList)
  else
    x.certificate == .omitted

def S (x : ClientCertificate) : Bool :=
  clientCertificateMessageAllowed x &&
  -- CertificateVerify (Section 4.5.2): MUST be sent when the Certificate
  -- message is non-empty; it cannot be sent without a certificate key.
  (x.sendsCertificateVerify == (x.certificate == .nonEmptyList)) &&
  -- Finished (Section 4.4.4): MUST be sent regardless of the Certificate.
  x.sendsFinished
end C7
namespace C8
def certificatePresenceRule (x : ClientCertificate) : Bool :=
  x.requested == (x.certificate != ClientCertificate.Certificate.omitted)

def emptyListWhenUnsuitable (x : ClientCertificate) : Bool :=
  !(x.requested && !x.suitable) ||
    x.certificate == ClientCertificate.Certificate.emptyList

def finishedAlwaysSent (x : ClientCertificate) : Bool :=
  x.sendsFinished

def verifyRequiredWhenNonEmpty (x : ClientCertificate) : Bool :=
  !(x.certificate == ClientCertificate.Certificate.nonEmptyList) ||
    x.sendsCertificateVerify

def verifyOnlyWithNonEmpty (x : ClientCertificate) : Bool :=
  !x.sendsCertificateVerify ||
    x.certificate == ClientCertificate.Certificate.nonEmptyList

def nonEmptyRequiresSuitable (x : ClientCertificate) : Bool :=
  !(x.certificate == ClientCertificate.Certificate.nonEmptyList) || x.suitable

def S (x : ClientCertificate) : Bool :=
  certificatePresenceRule x &&
  emptyListWhenUnsuitable x &&
  finishedAlwaysSent x &&
  verifyRequiredWhenNonEmpty x &&
  verifyOnlyWithNonEmpty x &&
  nonEmptyRequiresSuitable x
end C8
theorem e_0_1 : ∀ x : ClientCertificate, (C0.S x == C1.S x) = true := forall_of_points ClientCertificate.points_complete _ (by decide +kernel)
theorem e_0_3 : ∀ x : ClientCertificate, (C0.S x == C3.S x) = true := forall_of_points ClientCertificate.points_complete _ (by decide +kernel)
theorem e_0_4 : ∀ x : ClientCertificate, (C0.S x == C4.S x) = true := forall_of_points ClientCertificate.points_complete _ (by decide +kernel)
theorem e_0_5 : ∀ x : ClientCertificate, (C0.S x == C5.S x) = true := forall_of_points ClientCertificate.points_complete _ (by decide +kernel)
theorem e_0_6 : ∀ x : ClientCertificate, (C0.S x == C6.S x) = true := forall_of_points ClientCertificate.points_complete _ (by decide +kernel)
theorem e_0_7 : ∀ x : ClientCertificate, (C0.S x == C7.S x) = true := forall_of_points ClientCertificate.points_complete _ (by decide +kernel)
theorem e_0_8 : ∀ x : ClientCertificate, (C0.S x == C8.S x) = true := forall_of_points ClientCertificate.points_complete _ (by decide +kernel)
theorem n_0_2 : ∃ x : ClientCertificate, (C0.S x != C2.S x) = true := exists_of_index _ ClientCertificate.points 35 (by decide +kernel)
