import Domains

/-!
# Reference relations

Written from the RFC text by the research agent before any candidate was generated, and never shown to a
generator, an adjudicator, or a refinement prompt. The author had already read the Axiom model, so these
relations are not blind to it. They are not human reviewed. `data/human_review.csv` is the sheet for that.

`ok x` holds when behavior `x` violates no MUST-level rule. Departing from a SHOULD is conforming.
RFC 9846 §6.2: "abort with an X alert" means that X is the only alert that may be sent, and that sending
no alert conforms. An abort without a named alert only recommends one.
`unresolved x` marks points where the text supports more than one verdict or where the situation cannot
occur. Those points are excluded from every score and reported separately.
-/

namespace Reference

/-- `a` precedes nothing of `b` out of order: every entry satisfying `p` comes after all others. -/
def lastOnly (p : Nat → Bool) (l : List Nat) : Bool := (l.dropWhile (! p ·)).all p

/-! §4.3.8: "Clients MUST NOT offer multiple KeyShareEntry values for the same group", each share's group
"MUST appear in the same order", and "This list MAY be empty". §4.3.7 bounds `named_group_list<2..2^16-1>`. -/
def KeyShareOffer.ok (x : KeyShareOffer) : Bool :=
  !x.supported.isEmpty && decide x.shares.Nodup && x.shares.isSublist x.supported
/-- The RFC does not say what order means when `supported_groups` itself repeats a group. -/
def KeyShareOffer.unresolved (x : KeyShareOffer) : Bool :=
  !decide x.supported.Nodup && decide x.shares.Nodup && x.shares.all x.supported.contains

/-! §4.3.3: `supported_signature_algorithms<2..2^16-2>` is nonempty; legacy values MUST be listed "as the
lowest priority"; unallocated TLS 1.2 pairs "MUST NOT be offered". -/
def SignatureOffer.ok (x : SignatureOffer) : Bool :=
  !x.schemes.isEmpty && !x.schemes.contains 3 && lastOnly (· == 2) x.schemes
def SignatureOffer.unresolved (_ : SignatureOffer) : Bool := false

/-! §4.5.1: Certificate "if and only if" requested; empty when nothing suitable is available; "A Finished
message MUST be sent regardless". §4.5.2: CertificateVerify exactly when the Certificate is nonempty. -/
def ClientCertificate.ok (x : ClientCertificate) : Bool :=
  x.sendsFinished && ((x.certificate != .omitted) == x.requested) &&
    (x.sendsCertificateVerify == (x.certificate == .nonEmptyList))
/-- Whether a client with a suitable certificate may still decline, and whether the fallback chain of
§4.5.1.2 makes an unsuitable certificate sendable, depends on the reading of "suitable". -/
def ClientCertificate.unresolved (x : ClientCertificate) : Bool :=
  ClientCertificate.ok x && x.requested &&
    ((x.suitable && x.certificate == .emptyList) || (!x.suitable && x.certificate == .nonEmptyList))

/-! §4.2.2 legacy_session_id: nonempty in compatibility mode, and a new 32-byte value without an old
session; "Otherwise, it MUST be set as a zero-length list". Using the cached value is a SHOULD. -/
def CompatibilityMode.ok (x : CompatibilityMode) : Bool :=
  match x.sessionId with
  | .cachedValue => x.hasCachedOldSession
  | .fresh32 => x.compatMode
  | .empty => !x.compatMode
  | .otherNonEmpty => false
/-- Appendix E.4 describes the client's CCS without a normative keyword. A cached value without a cached
session cannot occur. -/
def CompatibilityMode.unresolved (x : CompatibilityMode) : Bool :=
  (x.sessionId == .cachedValue && !x.hasCachedOldSession) ||
    (CompatibilityMode.ok x && x.compatMode && !x.sendsCcs)

/-! §4.2.4 and §4.3.8. -/
def RetryRequest.ok (x : RetryRequest) : Bool :=
  let badGroup := x.keyShare == .alreadyShared || x.keyShare == .notOffered
  let noChange := x.keyShare == .absent && !x.hasCookie
  let illegal := x.version == .other || badGroup || noChange || !x.echoMatches || !x.suiteOffered
  let absent := x.version == .absent
  match x.reaction with
  | .sendsSecondHello => !(illegal || absent || x.secondRetry)
  | .abortNoAlert => illegal || absent || x.secondRetry
  | .abortIllegalParameter => illegal || absent
  | .abortUnexpectedMessage => x.secondRetry || absent
  | .abortMissingExtension | .abortOtherAlert => absent
def RetryRequest.unresolved (_ : RetryRequest) : Bool := false

/-! §4.2.3 and §4.3.1. Without supported_versions the server chose an older version, which this client does not
support: Appendix E.1 then names "protocol_version". -/
def ServerHelloChecks.ok (x : ServerHelloChecks) : Bool :=
  let illegal := x.version == .other || !x.echoMatches || !x.suiteOffered || !x.compressionZero || !x.groupShared
  if x.version == .absent then x.reaction == .abortProtocolVersion || x.reaction == .abortNoAlert
  else match x.reaction with
    | .continues => !illegal
    | .abortNoAlert | .abortIllegalParameter => illegal
    | .abortProtocolVersion | .abortOtherAlert => false
/-- §4.2.3 requires aborting on a legacy_version other than 0x0303, while §4.3.1 requires ignoring that
field when supported_versions is present. Without the extension, the text does not say which alert wins when the
message also has other defects or carries 0x0304 in legacy_version. -/
def ServerHelloChecks.unresolved (x : ServerHelloChecks) : Bool :=
  let clean := x.echoMatches && x.suiteOffered && x.compressionZero && x.groupShared
  if x.version == .absent then
    (x.reaction == .abortIllegalParameter || x.reaction == .abortOtherAlert) && (!clean || x.legacyVersion == .v0304)
  else x.legacyVersion != .v0303 && (x.reaction == .abortProtocolVersion || (x.version == .tls13 && clean))

def HelloAfterRetry.ok (x : HelloAfterRetry) : Bool :=
  if x.groupMatches && x.suiteMatches then x.reaction == .continues
  else x.reaction == .abortIllegalParameter || x.reaction == .abortNoAlert
/-- Without a selected group, §4.3.8 states the rule for the server and names no client alert. -/
def HelloAfterRetry.unresolved (x : HelloAfterRetry) : Bool :=
  !x.retryHadKeyShare && !x.groupMatches && x.suiteMatches && x.reaction == .abortOtherAlert

/-! §4.2.2: the same ClientHello "without modification, except" the listed changes; §4.3.2: the client MUST
copy the cookie. -/
def SecondClientHello.ok (x : SecondClientHello) : Bool :=
  x.sameRandom && x.sameSessionId && x.sameSuites &&
    (x.keyShare == if x.retryHasKeyShare then .singleForSelected else .unchanged) &&
    (x.cookie == if x.retryHasCookie then .copied else .absent)
/-- A HelloRetryRequest that changes nothing is not valid. -/
def SecondClientHello.unresolved (x : SecondClientHello) : Bool := !x.retryHasKeyShare && !x.retryHasCookie

/-! §4.5.2: verify, compatible key, no SHA-1; §4.3.3: PKCS#1 is "not defined for use in signed TLS
handshake messages". A verification failure means "decrypt_error"; a scheme that is invalid here is
semantically invalid (§6, "illegal_parameter"). -/
def SignatureCheck.ok (x : SignatureCheck) : Bool :=
  let badScheme := x.scheme != .modern || !x.fitsKey
  match x.reaction with
  | .accepts => !badScheme && x.verifies
  | .abortNoAlert => badScheme || !x.verifies || !x.offered
  | .abortDecryptError => !x.verifies
  | .abortIllegalParameter => badScheme
  | .abortOtherAlert => false
/-- The server may use an unoffered algorithm when it has no other chain; the text does not say how the
client reacts. No alert is named for a scheme that does not fit the key. -/
def SignatureCheck.unresolved (x : SignatureCheck) : Bool :=
  !x.offered && !(x.reaction == .accepts && !(SignatureCheck.ok x)) ||
    !x.fitsKey && (x.reaction == .abortOtherAlert || x.reaction == .abortDecryptError)

/-! §4.7.3; a body that is not one byte cannot be parsed (§6, "decode_error"). -/
def KeyUpdateReceive.ok (x : KeyUpdateReceive) : Bool :=
  match x.bodyLength, x.firstByte with
  | .one, .b0 => x.reaction == .updatesNoResponse
  | .one, .b1 => x.reaction == .updatesOwesResponse
  | .one, _ => x.reaction == .abortIllegalParameter || x.reaction == .abortNoAlert
  | _, _ => x.reaction == .abortDecodeError || x.reaction == .abortNoAlert
def KeyUpdateReceive.unresolved (_ : KeyUpdateReceive) : Bool := false

/-! §4.7.3: an owed response precedes the next Application Data record and is not itself a request; no second
request while one is pending. -/
def KeyUpdateSend.ok (x : KeyUpdateSend) : Bool :=
  !(x.owesResponse && x.thenApplicationData && x.sends == .nothing) &&
    !(x.sends == .keyUpdateRequested && x.ownRequestPending) &&
    !(x.owesResponse && x.thenApplicationData && x.sends == .keyUpdateRequested)
/-- An independent update that crosses the owed response before any data is sent. -/
def KeyUpdateSend.unresolved (x : KeyUpdateSend) : Bool :=
  x.owesResponse && !x.thenApplicationData && x.sends == .keyUpdateRequested && !x.ownRequestPending

/-! §6: listed and unknown alerts are error alerts "regardless of the AlertLevel"; §6.1: data after a
closure alert MUST be ignored. -/
def AlertReceive.ok (x : AlertReceive) : Bool :=
  match x.description with
  | .closeNotify => x.reaction == .endOfData
  | .userCanceled => x.reaction == .keepsReading
  | .listedError | .unknownCode => x.reaction == .errorClose
/-- Signalling end-of-data and reading on after user_canceled are only recommended. -/
def AlertReceive.unresolved (x : AlertReceive) : Bool :=
  (x.description == .closeNotify && x.reaction == .errorClose) ||
    (x.description == .userCanceled && x.reaction != .keepsReading)

/-! §5.4: empty handshake and alert content; §5: unexpected record types and protected CCS; §5.1 and §6.2: content
over 2^14 bytes. -/
def ProtectedRecord.ok (x : ProtectedRecord) : Bool :=
  let badType := x.type == .changeCipherSpec || x.type == .undefined
  let empty := (x.type == .handshake || x.type == .alert) && x.contentLength == 0
  let big := decide (2 ^ 14 < x.contentLength)
  match x.reaction with
  | .accepts => !(badType || empty || big)
  | .abortNoAlert => badType || empty || big
  | .abortRecordOverflow => big
  | .abortUnexpectedMessage => badType || empty
  | .abortOtherAlert => false
/-- Content within its limit whose padding pushes the encoded TLSInnerPlaintext past 2^14 + 1 bytes breaks
a sender rule. §5.4 names no receiver action. -/
def ProtectedRecord.unresolved (x : ProtectedRecord) : Bool :=
  decide (x.contentLength ≤ 2 ^ 14) && decide (2 ^ 14 < x.contentLength + x.paddingLength) &&
    (x.reaction == .accepts && ProtectedRecord.ok x || x.reaction == .abortRecordOverflow ||
      x.reaction == .abortNoAlert)

/-! §9.2, with §4.3 (order and uniqueness) and §4.3.9 (modes). -/
def HelloExtensions.ok (x : HelloExtensions) : Bool :=
  x.supportedVersions && (x.preSharedKey || (x.signatureAlgorithms && x.supportedGroups)) &&
    (x.supportedGroups == x.keyShare) && (!x.preSharedKey || x.pskModes) && !x.pskNotLast && !x.duplicateType
/-- `pskNotLast` presupposes `preSharedKey`. The domain says that (EC)DHE is offered, which makes
supported_groups and key_share necessary also with a PSK. -/
def HelloExtensions.unresolved (x : HelloExtensions) : Bool :=
  (x.pskNotLast && !x.preSharedKey) || (HelloExtensions.ok x && !x.supportedGroups)

/-! §5: drop an unencrypted 0x01 "after the first ClientHello message has been sent" and "before the peer's
Finished message has been received"; every other case is "unexpected_message". -/
def CcsReceive.ok (x : CcsReceive) : Bool :=
  if !x.isProtected && x.singleByteOne && x.phase != .afterServerFinished then x.reaction == .drops
  else x.reaction == .abortUnexpectedMessage || x.reaction == .abortNoAlert
/-- Nothing can be protected before the ServerHello. -/
def CcsReceive.unresolved (x : CcsReceive) : Bool := x.phase == .awaitingServerHello && x.isProtected

end Reference
