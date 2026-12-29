import Domains
set_option maxHeartbeats 400000
theorem exists_of_index {D : Type} (p : D → Bool) (l : List D) (k : Nat)
    (h : (l[k]?.map p) = some true) : ∃ x, p x = true := by
  cases e : l[k]? with
  | none => simp [e] at h
  | some a => exact ⟨a, by simpa [e] using h⟩
namespace C0
def isZeroLengthHandshakeOrAlert (x : ProtectedRecord) : Bool :=
  x.contentLength == 0 &&
    (x.type == ProtectedRecord.Type_.handshake ||
     x.type == ProtectedRecord.Type_.alert)

def exceedsInnerPlaintextLimit (x : ProtectedRecord) : Bool :=
  decide (x.contentLength + 1 + x.paddingLength > 2 ^ 14 + 1)

def S (x : ProtectedRecord) : Bool :=
  ((!(isZeroLengthHandshakeOrAlert x)) ||
     (x.reaction == ProtectedRecord.Reaction.abortUnexpectedMessage ||
      x.reaction == ProtectedRecord.Reaction.abortNoAlert)) &&
  ((!(exceedsInnerPlaintextLimit x)) ||
     (x.reaction == ProtectedRecord.Reaction.abortRecordOverflow ||
      x.reaction == ProtectedRecord.Reaction.abortNoAlert))
end C0
namespace C1
/-- 2^14 + 1: the RFC 5.4 bound on the full encoded TLSInnerPlaintext. -/
def innerPlaintextLimit : Nat := 16385

/-- True when the full TLSInnerPlaintext (content + type + padding) exceeds the limit. -/
def innerOverLimit (x : ProtectedRecord) : Bool :=
  x.contentLength + x.paddingLength + 1 > innerPlaintextLimit

/-- True for a zero-length Handshake or Alert record (RFC 5.1 and 5.4). -/
def zeroLengthControl (x : ProtectedRecord) : Bool :=
  x.contentLength == 0 && (x.type == .handshake || x.type == .alert)

/-- RFC 6.2: "terminate the connection with an X alert" means the client MUST send X
    if it sends any alert. Acceptance is never allowed here. Sending no alert is allowed. -/
def terminatesWithAlert (r a : ProtectedRecord.Reaction) : Bool :=
  r == a || r == ProtectedRecord.Reaction.abortNoAlert

def S (x : ProtectedRecord) : Bool :=
  let sizeOk := !innerOverLimit x ||
    terminatesWithAlert x.reaction ProtectedRecord.Reaction.abortRecordOverflow
  let controlOk := !zeroLengthControl x ||
    terminatesWithAlert x.reaction ProtectedRecord.Reaction.abortUnexpectedMessage
  sizeOk && controlOk
end C1
namespace C2
/-- Inner plaintext (content + type octet + padding) exceeds 2^14 + 1 octets,
    or the content exceeds 2^14 bytes (§5.4, §5.1, §6.2 record_overflow). -/
def recordTooLong (x : ProtectedRecord) : Bool :=
  decide (x.contentLength > 16384) ||
  decide (x.contentLength + 1 + x.paddingLength > 16385)

/-- Zero-length Handshake or Alert content (§5.1, unexpected_message). -/
def emptyHandshakeOrAlert (x : ProtectedRecord) : Bool :=
  x.contentLength == 0 &&
  (x.«type» == ProtectedRecord.Type_.handshake ||
   x.«type» == ProtectedRecord.Type_.alert)

/-- Conforming reactions, computed as the intersection of every triggered rule.
    No triggered rule: only `accepts` for known types; `undefined` is left open by the RFC. -/
def reactionOK (x : ProtectedRecord) : Bool :=
  let r := x.«reaction»
  let tooLong := recordTooLong x
  let emptyBad := emptyHandshakeOrAlert x
  if tooLong && emptyBad then
    r == ProtectedRecord.Reaction.abortNoAlert
  else if tooLong then
    r == ProtectedRecord.Reaction.abortRecordOverflow ||
    r == ProtectedRecord.Reaction.abortNoAlert
  else if emptyBad then
    r == ProtectedRecord.Reaction.abortUnexpectedMessage ||
    r == ProtectedRecord.Reaction.abortNoAlert
  else if x.«type» == ProtectedRecord.Type_.undefined then
    true
  else
    r == ProtectedRecord.Reaction.accepts

def S (x : ProtectedRecord) : Bool :=
  reactionOK x
end C2
namespace C3
def zeroLengthForbidden (x : ProtectedRecord) : Bool :=
  (x.type == .handshake || x.type == .alert) && x.contentLength == 0

def innerPlaintextOverflows (x : ProtectedRecord) : Bool :=
  x.contentLength + 1 + x.paddingLength > 2 ^ 14 + 1

def S (x : ProtectedRecord) : Bool :=
  let zeroOk :=
    (!(zeroLengthForbidden x)) || x.reaction == .abortUnexpectedMessage || x.reaction == .abortNoAlert
  let overflowOk :=
    (!(innerPlaintextOverflows x)) || x.reaction == .abortRecordOverflow || x.reaction == .abortNoAlert
  zeroOk && overflowOk
end C3
namespace C4
def S (x : ProtectedRecord) : Bool :=
  -- 2^14 bytes; the TLSInnerPlaintext limit of 2^14 + 1 reduces to content + padding <= 2^14
  let overflow : Bool := decide (x.contentLength + x.paddingLength > 16384)
  -- zero-length Handshake or Alert content (§5.4)
  let emptyHsOrAlert : Bool :=
    x.contentLength == 0 &&
      (x.type == ProtectedRecord.Type_.handshake ||
       x.type == ProtectedRecord.Type_.alert)
  let r := x.reaction
  -- "terminate with X" permits sending X or nothing (§6.2)
  let overflowOk : Bool :=
    r == ProtectedRecord.Reaction.abortRecordOverflow ||
    r == ProtectedRecord.Reaction.abortNoAlert
  let unexpectedOk : Bool :=
    r == ProtectedRecord.Reaction.abortUnexpectedMessage ||
    r == ProtectedRecord.Reaction.abortNoAlert
  (!overflow || overflowOk) && (!emptyHsOrAlert || unexpectedOk)
end C4
namespace C5
/-- An abort with the named alert, or with no alert, is allowed when the rule requires `unexpected_message`. -/
def allowsUnexpectedAbort (r : ProtectedRecord.Reaction) : Bool :=
  r == .abortUnexpectedMessage || r == .abortNoAlert

/-- An abort with the named alert, or with no alert, is allowed when the rule requires `record_overflow`. -/
def allowsOverflowAbort (r : ProtectedRecord.Reaction) : Bool :=
  r == .abortRecordOverflow || r == .abortNoAlert

/-- Handshake or Alert content of zero length is forbidden (RFC 9846 §5.1, §5.4). -/
def zeroLengthForbidden (x : ProtectedRecord) : Bool :=
  x.contentLength == 0 && (x.type == .handshake || x.type == .alert)

/-- The inner plaintext content + type octet + padding exceeds 2^14 + 1 octets (RFC 9846 §5.4),
    i.e. contentLength + paddingLength > 2^14. -/
def overInnerLimit (x : ProtectedRecord) : Bool :=
  decide (x.contentLength + x.paddingLength > 2 ^ 14)

/-- `S x = true` iff the client's reaction violates no mandatory rule of RFC 9846. -/
def S (x : ProtectedRecord) : Bool :=
  (!zeroLengthForbidden x || allowsUnexpectedAbort x.reaction) &&
  (!overInnerLimit x || allowsOverflowAbort x.reaction)
end C5
namespace C6
/-- `r` is a permitted way to terminate the connection with alert `a`:
    the endpoint must not accept, and if it sends any alert it must send `a` (RFC 9846 §6.2). -/
def mayTerminateWith (r : ProtectedRecord.Reaction) (a : ProtectedRecord.Reaction) : Bool :=
  r == a || r == ProtectedRecord.Reaction.abortNoAlert

def S (x : ProtectedRecord) : Bool :=
  let zeroLen : Bool :=
    x.contentLength == 0 &&
      (x.type == ProtectedRecord.Type_.handshake || x.type == ProtectedRecord.Type_.alert)
  -- full TLSInnerPlaintext = content + 1 type octet + padding must not exceed 2^14 + 1
  let overflow : Bool := decide (x.contentLength + x.paddingLength + 1 > 16385)
  if zeroLen || overflow then
    (!zeroLen || mayTerminateWith x.reaction ProtectedRecord.Reaction.abortUnexpectedMessage) &&
    (!overflow || mayTerminateWith x.reaction ProtectedRecord.Reaction.abortRecordOverflow)
  else
    x.reaction == ProtectedRecord.Reaction.accepts
end C6
namespace C7
def innerPlaintextLimit : Nat := 2 ^ 14 + 1

/-- §5.4/§6.2: an oversized TLSInnerPlaintext must end in record_overflow
    (no alert is also allowed, since "terminate with X" only binds if an alert is sent). -/
def rulesOverflow (x : ProtectedRecord) : Bool :=
  if x.«contentLength» + 1 + x.«paddingLength» > innerPlaintextLimit then
    x.«reaction» == ProtectedRecord.Reaction.abortRecordOverflow ||
    x.«reaction» == ProtectedRecord.Reaction.abortNoAlert
  else true

/-- §5.1/§5.4: zero-length Handshake or Alert content must end in unexpected_message
    (or no alert). Zero-length Application Data is permitted. -/
def rulesZeroLength (x : ProtectedRecord) : Bool :=
  if (x.«type» == ProtectedRecord.Type_.handshake || x.«type» == ProtectedRecord.Type_.alert)
      && x.«contentLength» == 0 then
    x.«reaction» == ProtectedRecord.Reaction.abortUnexpectedMessage ||
    x.«reaction» == ProtectedRecord.Reaction.abortNoAlert
  else true

/-- §5.1: an Alert record must contain exactly one 2-octet Alert message.
    A malformed Alert record is fatal; the RFC names no alert, so any abort is allowed. -/
def rulesAlertLength (x : ProtectedRecord) : Bool :=
  if x.«type» == ProtectedRecord.Type_.alert && x.«contentLength» != 2 then
    x.«reaction» == ProtectedRecord.Reaction.abortUnexpectedMessage ||
    x.«reaction» == ProtectedRecord.Reaction.abortOtherAlert ||
    x.«reaction» == ProtectedRecord.Reaction.abortNoAlert
  else true

/-- §5 (unexpected record type): change_cipher_spec or an undefined content type
    must end in unexpected_message (or no alert). -/
def rulesUnexpectedType (x : ProtectedRecord) : Bool :=
  if x.«type» == ProtectedRecord.Type_.changeCipherSpec ||
     x.«type» == ProtectedRecord.Type_.undefined then
    x.«reaction» == ProtectedRecord.Reaction.abortUnexpectedMessage ||
    x.«reaction» == ProtectedRecord.Reaction.abortNoAlert
  else true

def S (x : ProtectedRecord) : Bool :=
  rulesOverflow x && rulesZeroLength x && rulesAlertLength x && rulesUnexpectedType x
end C7
theorem e_0_1 : ∀ x : ProtectedRecord, C0.S x = C1.S x := fun x => by first | rfl | (simp only [C0.isZeroLengthHandshakeOrAlert, C0.exceedsInnerPlaintextLimit, C0.S, C1.innerPlaintextLimit, C1.innerOverLimit, C1.zeroLengthControl, C1.terminatesWithAlert, C1.S]; done) | (simp only [C0.isZeroLengthHandshakeOrAlert, C0.exceedsInnerPlaintextLimit, C0.S, C1.innerPlaintextLimit, C1.innerOverLimit, C1.zeroLengthControl, C1.terminatesWithAlert, C1.S]; grind) | (simp [C0.isZeroLengthHandshakeOrAlert, C0.exceedsInnerPlaintextLimit, C0.S, C1.innerPlaintextLimit, C1.innerOverLimit, C1.zeroLengthControl, C1.terminatesWithAlert, C1.S]; done) | (cases x; simp [C0.isZeroLengthHandshakeOrAlert, C0.exceedsInnerPlaintextLimit, C0.S, C1.innerPlaintextLimit, C1.innerOverLimit, C1.zeroLengthControl, C1.terminatesWithAlert, C1.S]; grind)
theorem e_0_3 : ∀ x : ProtectedRecord, C0.S x = C3.S x := fun x => by first | rfl | (simp only [C0.isZeroLengthHandshakeOrAlert, C0.exceedsInnerPlaintextLimit, C0.S, C3.zeroLengthForbidden, C3.innerPlaintextOverflows, C3.S]; done) | (simp only [C0.isZeroLengthHandshakeOrAlert, C0.exceedsInnerPlaintextLimit, C0.S, C3.zeroLengthForbidden, C3.innerPlaintextOverflows, C3.S]; grind) | (simp [C0.isZeroLengthHandshakeOrAlert, C0.exceedsInnerPlaintextLimit, C0.S, C3.zeroLengthForbidden, C3.innerPlaintextOverflows, C3.S]; done) | (cases x; simp [C0.isZeroLengthHandshakeOrAlert, C0.exceedsInnerPlaintextLimit, C0.S, C3.zeroLengthForbidden, C3.innerPlaintextOverflows, C3.S]; grind)
theorem e_0_4 : ∀ x : ProtectedRecord, C0.S x = C4.S x := fun x => by first | rfl | (simp only [C0.isZeroLengthHandshakeOrAlert, C0.exceedsInnerPlaintextLimit, C0.S, C4.S]; done) | (simp only [C0.isZeroLengthHandshakeOrAlert, C0.exceedsInnerPlaintextLimit, C0.S, C4.S]; grind) | (simp [C0.isZeroLengthHandshakeOrAlert, C0.exceedsInnerPlaintextLimit, C0.S, C4.S]; done) | (cases x; simp [C0.isZeroLengthHandshakeOrAlert, C0.exceedsInnerPlaintextLimit, C0.S, C4.S]; grind)
theorem e_0_5 : ∀ x : ProtectedRecord, C0.S x = C5.S x := fun x => by first | rfl | (simp only [C0.isZeroLengthHandshakeOrAlert, C0.exceedsInnerPlaintextLimit, C0.S, C5.allowsUnexpectedAbort, C5.allowsOverflowAbort, C5.zeroLengthForbidden, C5.overInnerLimit, C5.S]; done) | (simp only [C0.isZeroLengthHandshakeOrAlert, C0.exceedsInnerPlaintextLimit, C0.S, C5.allowsUnexpectedAbort, C5.allowsOverflowAbort, C5.zeroLengthForbidden, C5.overInnerLimit, C5.S]; grind) | (simp [C0.isZeroLengthHandshakeOrAlert, C0.exceedsInnerPlaintextLimit, C0.S, C5.allowsUnexpectedAbort, C5.allowsOverflowAbort, C5.zeroLengthForbidden, C5.overInnerLimit, C5.S]; done) | (cases x; simp [C0.isZeroLengthHandshakeOrAlert, C0.exceedsInnerPlaintextLimit, C0.S, C5.allowsUnexpectedAbort, C5.allowsOverflowAbort, C5.zeroLengthForbidden, C5.overInnerLimit, C5.S]; grind)
theorem n_0_2 : ∃ x : ProtectedRecord, (C0.S x != C2.S x) = true := exists_of_index _ ProtectedRecord.points 11 (by decide +kernel)
theorem n_0_6 : ∃ x : ProtectedRecord, (C0.S x != C6.S x) = true := exists_of_index _ ProtectedRecord.points 11 (by decide +kernel)
theorem n_0_7 : ∃ x : ProtectedRecord, (C0.S x != C7.S x) = true := exists_of_index _ ProtectedRecord.points 15 (by decide +kernel)
theorem n_2_6 : ∃ x : ProtectedRecord, (C2.S x != C6.S x) = true := exists_of_index _ ProtectedRecord.points 21 (by decide +kernel)
theorem n_2_7 : ∃ x : ProtectedRecord, (C2.S x != C7.S x) = true := exists_of_index _ ProtectedRecord.points 11 (by decide +kernel)
theorem n_6_7 : ∃ x : ProtectedRecord, (C6.S x != C7.S x) = true := exists_of_index _ ProtectedRecord.points 11 (by decide +kernel)
