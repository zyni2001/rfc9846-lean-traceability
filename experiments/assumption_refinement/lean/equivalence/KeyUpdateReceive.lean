import Domains
set_option maxHeartbeats 400000
theorem exists_of_index {D : Type} (p : D → Bool) (l : List D) (k : Nat)
    (h : (l[k]?.map p) = some true) : ∃ x, p x = true := by
  cases e : l[k]? with
  | none => simp [e] at h
  | some a => exact ⟨a, by simpa [e] using h⟩
namespace C0
def S (x : KeyUpdateReceive) : Bool :=
  match x.bodyLength with
  | .one =>
    if x.firstByte == .b0 then
      x.reaction == .updatesNoResponse || x.reaction == .updatesOwesResponse
    else if x.firstByte == .b1 then
      x.reaction == .updatesOwesResponse
    else
      x.reaction == .abortIllegalParameter || x.reaction == .abortNoAlert
  | _ =>
    x.reaction == .abortDecodeError || x.reaction == .abortNoAlert
end C0
namespace C1
def imp (p q : Bool) : Bool := !p || q

def isSyntaxOk (x : KeyUpdateReceive) : Bool := x.bodyLength == .one

def isValidFirst (x : KeyUpdateReceive) : Bool :=
  x.firstByte == .b0 || x.firstByte == .b1

def S (x : KeyUpdateReceive) : Bool :=
  imp (!isSyntaxOk x)
      (x.reaction == .abortDecodeError || x.reaction == .abortNoAlert) &&
  imp (isSyntaxOk x && !isValidFirst x)
      (x.reaction == .abortIllegalParameter || x.reaction == .abortNoAlert) &&
  imp (isSyntaxOk x && x.firstByte == .b1)
      (x.reaction == .updatesOwesResponse) &&
  imp (isSyntaxOk x && x.firstByte == .b0)
      (x.reaction == .updatesNoResponse || x.reaction == .updatesOwesResponse)
end C1
namespace C2
def S (x : KeyUpdateReceive) : Bool :=
  if x.bodyLength == KeyUpdateReceive.BodyLength.zero
      || x.bodyLength == KeyUpdateReceive.BodyLength.two then
    -- syntax error: must terminate with decode_error; if any alert is sent it must be decode_error
    x.reaction == KeyUpdateReceive.Reaction.abortDecodeError
      || x.reaction == KeyUpdateReceive.Reaction.abortNoAlert
  else if x.firstByte == KeyUpdateReceive.FirstByte.b2
      || x.firstByte == KeyUpdateReceive.FirstByte.b255 then
    -- invalid enum: must terminate with illegal_parameter; if any alert is sent it must be illegal_parameter
    x.reaction == KeyUpdateReceive.Reaction.abortIllegalParameter
      || x.reaction == KeyUpdateReceive.Reaction.abortNoAlert
  else if x.firstByte == KeyUpdateReceive.FirstByte.b1 then
    -- update_requested: must update receiving keys and owe a KeyUpdate response
    x.reaction == KeyUpdateReceive.Reaction.updatesOwesResponse
  else
    -- update_not_requested (b0): must update receiving keys; no response is mandated
    x.reaction == KeyUpdateReceive.Reaction.updatesNoResponse
      || x.reaction == KeyUpdateReceive.Reaction.updatesOwesResponse
end C2
namespace C3
def S (x : KeyUpdateReceive) : Bool :=
  -- Permitted reactions when the message must cause termination
  -- with decode_error (syntax violation, §6).
  let decodeErrorOK : Bool :=
    x.reaction == KeyUpdateReceive.Reaction.abortDecodeError ||
    x.reaction == KeyUpdateReceive.Reaction.abortNoAlert
  -- Permitted reactions when the message must cause termination
  -- with illegal_parameter (semantic violation, §6).
  let illegalParameterOK : Bool :=
    x.reaction == KeyUpdateReceive.Reaction.abortIllegalParameter ||
    x.reaction == KeyUpdateReceive.Reaction.abortNoAlert
  match x.bodyLength, x.firstByte with
  | KeyUpdateReceive.BodyLength.zero, _ => decodeErrorOK
  | KeyUpdateReceive.BodyLength.two, _ => decodeErrorOK
  | KeyUpdateReceive.BodyLength.one, KeyUpdateReceive.FirstByte.b0 =>
      x.reaction == KeyUpdateReceive.Reaction.updatesNoResponse ||
      x.reaction == KeyUpdateReceive.Reaction.updatesOwesResponse
  | KeyUpdateReceive.BodyLength.one, KeyUpdateReceive.FirstByte.b1 =>
      x.reaction == KeyUpdateReceive.Reaction.updatesOwesResponse
  | KeyUpdateReceive.BodyLength.one, KeyUpdateReceive.FirstByte.b2 => illegalParameterOK
  | KeyUpdateReceive.BodyLength.one, KeyUpdateReceive.FirstByte.b255 => illegalParameterOK
end C3
namespace C4
/-- Syntax: the KeyUpdate body is exactly one byte (Section 6 Note: otherwise it cannot be parsed). -/
def wellFormed (x : KeyUpdateReceive) : Bool :=
  x.bodyLength == .one

/-- Semantics: request_update is update_not_requested (0) or update_requested (1). -/
def knownRequest (x : KeyUpdateReceive) : Bool :=
  x.firstByte == .b0 || x.firstByte == .b1

/-- Reactions the RFC permits for a message of this shape.
    Abort rules: "terminate with an X alert" requires X if any alert is sent (Section 6.2),
    so sending no alert is permitted. Updating is required for valid messages.
    Owing a response is required when request_update = 1 and is left open when it is 0. -/
def permitted (x : KeyUpdateReceive) : Bool :=
  if !wellFormed x then
    x.reaction == .abortDecodeError || x.reaction == .abortNoAlert
  else if !knownRequest x then
    x.reaction == .abortIllegalParameter || x.reaction == .abortNoAlert
  else if x.firstByte == .b1 then
    x.reaction == .updatesOwesResponse
  else
    x.reaction == .updatesNoResponse || x.reaction == .updatesOwesResponse

def S (x : KeyUpdateReceive) : Bool :=
  permitted x
end C4
namespace C5
def isMalformedBody (x : KeyUpdateReceive) : Bool :=
  x.bodyLength == .zero || x.bodyLength == .two

def isInvalidRequestValue (x : KeyUpdateReceive) : Bool :=
  x.bodyLength == .one && (x.firstByte == .b2 || x.firstByte == .b255)

def S (x : KeyUpdateReceive) : Bool :=
  if isMalformedBody x then
    x.reaction == .abortDecodeError || x.reaction == .abortNoAlert
  else if isInvalidRequestValue x then
    x.reaction == .abortIllegalParameter || x.reaction == .abortNoAlert
  else if x.firstByte == .b1 then
    x.reaction == .updatesOwesResponse
  else
    x.reaction == .updatesNoResponse || x.reaction == .updatesOwesResponse
end C5
namespace C6
def S (x : KeyUpdateReceive) : Bool :=
  if x.bodyLength != .one then
    x.reaction == .abortDecodeError || x.reaction == .abortNoAlert
  else if x.firstByte == .b0 then
    x.reaction == .updatesNoResponse || x.reaction == .updatesOwesResponse
  else if x.firstByte == .b1 then
    x.reaction == .updatesOwesResponse
  else
    x.reaction == .abortIllegalParameter || x.reaction == .abortNoAlert
end C6
namespace C7
def S (x : KeyUpdateReceive) : Bool :=
  match x.bodyLength with
  | .zero | .two =>
      x.reaction == .abortDecodeError || x.reaction == .abortNoAlert
  | .one =>
      match x.firstByte with
      | .b0 =>
          x.reaction == .updatesNoResponse || x.reaction == .updatesOwesResponse
      | .b1 =>
          x.reaction == .updatesOwesResponse
      | .b2 | .b255 =>
          x.reaction == .abortIllegalParameter || x.reaction == .abortNoAlert
end C7
namespace C8
def S (x : KeyUpdateReceive) : Bool :=
  match x.bodyLength, x.firstByte with
  | .zero, _ => x.reaction == .abortDecodeError || x.reaction == .abortNoAlert
  | .two, _ => x.reaction == .abortDecodeError || x.reaction == .abortNoAlert
  | .one, .b0 => x.reaction == .updatesNoResponse || x.reaction == .updatesOwesResponse
  | .one, .b1 => x.reaction == .updatesOwesResponse
  | .one, _ => x.reaction == .abortIllegalParameter || x.reaction == .abortNoAlert
end C8
theorem e_0_1 : ∀ x : KeyUpdateReceive, (C0.S x == C1.S x) = true := forall_of_points KeyUpdateReceive.points_complete _ (by decide +kernel)
theorem e_0_2 : ∀ x : KeyUpdateReceive, (C0.S x == C2.S x) = true := forall_of_points KeyUpdateReceive.points_complete _ (by decide +kernel)
theorem e_0_3 : ∀ x : KeyUpdateReceive, (C0.S x == C3.S x) = true := forall_of_points KeyUpdateReceive.points_complete _ (by decide +kernel)
theorem e_0_4 : ∀ x : KeyUpdateReceive, (C0.S x == C4.S x) = true := forall_of_points KeyUpdateReceive.points_complete _ (by decide +kernel)
theorem e_0_5 : ∀ x : KeyUpdateReceive, (C0.S x == C5.S x) = true := forall_of_points KeyUpdateReceive.points_complete _ (by decide +kernel)
theorem e_0_6 : ∀ x : KeyUpdateReceive, (C0.S x == C6.S x) = true := forall_of_points KeyUpdateReceive.points_complete _ (by decide +kernel)
theorem e_0_7 : ∀ x : KeyUpdateReceive, (C0.S x == C7.S x) = true := forall_of_points KeyUpdateReceive.points_complete _ (by decide +kernel)
theorem e_0_8 : ∀ x : KeyUpdateReceive, (C0.S x == C8.S x) = true := forall_of_points KeyUpdateReceive.points_complete _ (by decide +kernel)
