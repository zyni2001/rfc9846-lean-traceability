import Reference

/-!
# Policies that recover the pinned model from the reference relation

For each domain, `policy` is what the pinned client adds to the RFC relation and `deviation` is what it does
against that relation. `refine/profiles.py` checks with the Lean kernel that, on every listed point,

  model x = ((ok x || unresolved x) && policy x) || deviation x

where `model` is the recorded result of running Axiom's functions. No `policy` mentions `ok`. The policies were
written after reading the model, so the equation shows a factorization, not an independent prediction.
-/

namespace Profile

/-- Only the two supported groups, at least one share, and shares in the order of supported_groups. -/
def KeyShareOffer.policy (x : KeyShareOffer) : Bool :=
  !x.shares.isEmpty && x.supported.all (· < 2) && x.shares.isSublist x.supported
/-- Repeated groups reach the key shares. -/
def KeyShareOffer.deviation (x : KeyShareOffer) : Bool :=
  KeyShareOffer.policy x && !decide x.shares.Nodup

/-- Only supported schemes, which exclude SHA-1 and unallocated pairs. -/
def SignatureOffer.policy (x : SignatureOffer) : Bool := x.schemes.all (· < 2)
def SignatureOffer.deviation (_ : SignatureOffer) : Bool := false

/-- The client has no credentials. -/
def ClientCertificate.policy (x : ClientCertificate) : Bool := x.certificate != .nonEmptyList
def ClientCertificate.deviation (_ : ClientCertificate) : Bool := false

/-- Compatibility mode is always on, with a new session ID and the dummy record. -/
def CompatibilityMode.policy (x : CompatibilityMode) : Bool :=
  x.compatMode && x.sessionId == .fresh32 && x.sendsCcs
def CompatibilityMode.deviation (_ : CompatibilityMode) : Bool := false

/-- One fixed order of checks, and always an alert. -/
def RetryRequest.policy (x : RetryRequest) : Bool :=
  x.reaction ==
    if x.secondRetry then .abortUnexpectedMessage
    else if !x.echoMatches || !x.suiteOffered || x.version == .other || x.keyShare == .alreadyShared ||
      x.keyShare == .notOffered then .abortIllegalParameter
    else if x.version == .absent then .abortMissingExtension
    else if x.keyShare == .absent && !x.hasCookie then .abortIllegalParameter
    else .sendsSecondHello
def RetryRequest.deviation (_ : RetryRequest) : Bool := false

def ServerHelloChecks.choice (x : ServerHelloChecks) : ServerHelloChecks.Reaction :=
  if x.version == .absent && x.legacyVersion != .v0304 then .abortProtocolVersion
  else if x.version == .other || !x.echoMatches || !x.suiteOffered || !x.compressionZero || !x.groupShared then
    .abortIllegalParameter
  else .continues
def ServerHelloChecks.policy (x : ServerHelloChecks) : Bool := x.reaction == ServerHelloChecks.choice x
/-- legacy_version 0x0304 stands in for an absent supported_versions extension. -/
def ServerHelloChecks.deviation (x : ServerHelloChecks) : Bool :=
  x.version == .absent && x.legacyVersion == .v0304 && x.reaction == .continues && ServerHelloChecks.policy x

/-- Always an alert when aborting. -/
def HelloAfterRetry.policy (x : HelloAfterRetry) : Bool :=
  x.reaction == .continues || x.reaction == .abortIllegalParameter
def HelloAfterRetry.deviation (_ : HelloAfterRetry) : Bool := false

/-- Padding never changes, and a retry that changes nothing is not answered. -/
def SecondClientHello.policy (x : SecondClientHello) : Bool :=
  !x.paddingChanged && (x.retryHasKeyShare || x.retryHasCookie)
def SecondClientHello.deviation (_ : SecondClientHello) : Bool := false

/-- One fixed order of checks, and an unoffered scheme is always refused. -/
def SignatureCheck.policy (x : SignatureCheck) : Bool :=
  x.reaction ==
    if x.scheme != .modern || !x.fitsKey then .abortIllegalParameter
    else if !x.offered then .abortOtherAlert
    else if !x.verifies then .abortDecryptError else .accepts
def SignatureCheck.deviation (_ : SignatureCheck) : Bool := false

/-- Always an alert when aborting. -/
def KeyUpdateReceive.policy (x : KeyUpdateReceive) : Bool := x.reaction != .abortNoAlert
def KeyUpdateReceive.deviation (_ : KeyUpdateReceive) : Bool := false

/-- The client only answers requests. It never starts an update. -/
def KeyUpdateSend.policy (x : KeyUpdateSend) : Bool :=
  !x.ownRequestPending && x.sends != .keyUpdateRequested && (x.owesResponse || x.sends == .nothing)
def KeyUpdateSend.deviation (_ : KeyUpdateSend) : Bool := false

/-- The recommended reaction to closure alerts. -/
def AlertReceive.policy (x : AlertReceive) : Bool :=
  x.reaction == match x.description with
    | .closeNotify => .endOfData | .userCanceled => .keepsReading | _ => .errorClose
def AlertReceive.deviation (_ : AlertReceive) : Bool := false

/-- One fixed order of checks, always an alert, and padding is not counted against the limit. -/
def ProtectedRecord.policy (x : ProtectedRecord) : Bool :=
  x.reaction ==
    if 2 ^ 14 < x.contentLength then .abortRecordOverflow
    else if x.type == .changeCipherSpec || x.type == .undefined then .abortUnexpectedMessage
    else if x.contentLength == 0 && x.type != .applicationData then .abortUnexpectedMessage
    else .accepts
def ProtectedRecord.deviation (_ : ProtectedRecord) : Bool := false

/-- (EC)DHE without a PSK offer, although the modes are listed. -/
def HelloExtensions.policy (x : HelloExtensions) : Bool := !x.preSharedKey && x.pskModes && !x.pskNotLast
def HelloExtensions.deviation (_ : HelloExtensions) : Bool := false

def CcsReceive.policy (x : CcsReceive) : Bool :=
  x.reaction == if !x.isProtected && x.singleByteOne && x.phase != .awaitingServerHello then .drops
    else .abortUnexpectedMessage
/-- The dropping window starts at the ServerHello instead of the ClientHello and outlasts the server's Finished. -/
def CcsReceive.deviation (x : CcsReceive) : Bool :=
  CcsReceive.policy x && !x.isProtected && x.singleByteOne && x.phase != .beforeServerFinished

end Profile
