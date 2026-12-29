import Domains
set_option maxHeartbeats 400000
theorem exists_of_index {D : Type} (p : D → Bool) (l : List D) (k : Nat)
    (h : (l[k]?.map p) = some true) : ∃ x, p x = true := by
  cases e : l[k]? with
  | none => simp [e] at h
  | some a => exact ⟨a, by simpa [e] using h⟩
namespace C0
def inWindow (p : CcsReceive.Phase) : Bool :=
  p == .awaitingServerHello || p == .beforeServerFinished

def legalDummyCcs (x : CcsReceive) : Bool :=
  inWindow x.phase && !x.isProtected && x.singleByteOne

def S (x : CcsReceive) : Bool :=
  if legalDummyCcs x then
    x.reaction == .drops
  else
    x.reaction == .abortUnexpectedMessage || x.reaction == .abortNoAlert
end C0
namespace C1
def isWindow (p : CcsReceive.Phase) : Bool :=
  p == .awaitingServerHello || p == .beforeServerFinished

/-- Under §6.2, "terminate with X alert" allows sending no alert at all. -/
def mayAbortUnexpected (r : CcsReceive.Reaction) : Bool :=
  r == .abortUnexpectedMessage || r == .abortNoAlert

def S (x : CcsReceive) : Bool :=
  -- A1: unprotected 0x01 inside the drop window => MUST drop
  ((!(!x.isProtected && x.singleByteOne && isWindow x.phase)) || x.reaction == .drops) &&
  -- A2: protected change_cipher_spec => MUST abort with unexpected_message (if any alert)
  ((!x.isProtected) || mayAbortUnexpected x.reaction) &&
  -- A3: unprotected, not single byte 0x01 => MUST abort with unexpected_message (if any alert)
  (x.isProtected || x.singleByteOne || mayAbortUnexpected x.reaction) &&
  -- A4: unprotected 0x01 after server Finished => unexpected record type, MUST terminate
  ((!(!x.isProtected && x.singleByteOne && x.phase == .afterServerFinished)) || mayAbortUnexpected x.reaction)
end C1
namespace C2
/-- §6.2: "abort with an X alert" requires X if any alert is sent; sending no alert is allowed. -/
def abortsWithUnexpectedMessage (r : CcsReceive.Reaction) : Bool :=
  r == .abortUnexpectedMessage || r == .abortNoAlert

/-- §5 R1: unprotected single-byte 0x01 change_cipher_spec, received after the first
    ClientHello and before the peer's Finished, MUST be dropped. -/
def mustDrop (x : CcsReceive) : Bool :=
  x.phase != .afterServerFinished && !x.isProtected && x.singleByteOne

/-- §5 R2/R3: every other change_cipher_spec record (other value, protected, or
    received after the peer's Finished) MUST abort with unexpected_message. -/
def S (x : CcsReceive) : Bool :=
  if mustDrop x then
    x.reaction == .drops
  else
    abortsWithUnexpectedMessage x.reaction
end C2
namespace C3
/-- The record is an unprotected single-byte 0x01 CCS received in a phase where the
    client must drop it (after the first ClientHello, before the peer's Finished). -/
def mustDropCcs (x : CcsReceive) : Bool :=
  (x.phase == CcsReceive.Phase.awaitingServerHello
    || x.phase == CcsReceive.Phase.beforeServerFinished)
  && !x.isProtected
  && x.singleByteOne

/-- An abort that the RFC permits for an unexpected or protected CCS record:
    the alert, if any, must be unexpected_message (Section 6.2), so either
    the unexpected_message alert or no alert. -/
def permittedAbortCcs (x : CcsReceive) : Bool :=
  x.reaction == CcsReceive.Reaction.abortUnexpectedMessage
    || x.reaction == CcsReceive.Reaction.abortNoAlert

def S (x : CcsReceive) : Bool :=
  if mustDropCcs x then
    x.reaction == CcsReceive.Reaction.drops
  else
    permittedAbortCcs x
end C3
namespace C4
def S (x : CcsReceive) : Bool :=
  let benignDrop : Bool := x.singleByteOne && !x.isProtected
  match x.phase with
  | .afterServerFinished =>
      x.reaction == .abortUnexpectedMessage || x.reaction == .abortNoAlert
  | .awaitingServerHello | .beforeServerFinished =>
      if benignDrop then
        x.reaction == .drops
      else
        x.reaction == .abortUnexpectedMessage || x.reaction == .abortNoAlert
end C4
namespace C5
def abortsAsRequired (r : CcsReceive.Reaction) : Bool :=
  r == .abortUnexpectedMessage || r == .abortNoAlert

def S (x : CcsReceive) : Bool :=
  if x.isProtected then
    abortsAsRequired x.reaction
  else if !x.singleByteOne then
    abortsAsRequired x.reaction
  else if x.phase == .afterServerFinished then
    abortsAsRequired x.reaction
  else
    x.reaction == .drops
end C5
namespace C6
def S (x : CcsReceive) : Bool :=
  let unencryptedOne := !x.isProtected && x.singleByteOne
  let beforeFinished := x.phase == .awaitingServerHello || x.phase == .beforeServerFinished
  if unencryptedOne && beforeFinished then
    x.reaction == .drops
  else
    x.reaction == .abortUnexpectedMessage || x.reaction == .abortNoAlert
end C6
namespace C7
def S (x : CcsReceive) : Bool :=
  let abortOK : Bool :=
    x.reaction == .abortUnexpectedMessage || x.reaction == .abortNoAlert
  if x.isProtected then
    abortOK
  else if x.singleByteOne && x.phase != .afterServerFinished then
    x.reaction == .drops
  else
    abortOK
end C7
namespace C8
def S (x : CcsReceive) : Bool :=
  -- An abort "with unexpected_message" (Section 6.2): if any alert is sent, it must be
  -- unexpected_message. Sending no alert also conforms.
  let abortOk : Bool :=
    x.reaction == .abortUnexpectedMessage || x.reaction == .abortNoAlert
  -- A dummy CCS record (Section 5): unencrypted and the single byte 0x01.
  let dummyRecord : Bool := !x.isProtected && x.singleByteOne
  if x.phase == .afterServerFinished then
    -- Post-Finished CCS is an unexpected record type (Section 5).
    abortOk
  else if dummyRecord then
    -- Inside the window, a dummy CCS MUST be dropped (Section 5).
    x.reaction == .drops
  else
    -- Inside the window, any other CCS MUST abort with unexpected_message (Section 5).
    abortOk
end C8
theorem e_0_1 : ∀ x : CcsReceive, (C0.S x == C1.S x) = true := forall_of_points CcsReceive.points_complete _ (by decide +kernel)
theorem e_0_2 : ∀ x : CcsReceive, (C0.S x == C2.S x) = true := forall_of_points CcsReceive.points_complete _ (by decide +kernel)
theorem e_0_3 : ∀ x : CcsReceive, (C0.S x == C3.S x) = true := forall_of_points CcsReceive.points_complete _ (by decide +kernel)
theorem e_0_4 : ∀ x : CcsReceive, (C0.S x == C4.S x) = true := forall_of_points CcsReceive.points_complete _ (by decide +kernel)
theorem e_0_5 : ∀ x : CcsReceive, (C0.S x == C5.S x) = true := forall_of_points CcsReceive.points_complete _ (by decide +kernel)
theorem e_0_6 : ∀ x : CcsReceive, (C0.S x == C6.S x) = true := forall_of_points CcsReceive.points_complete _ (by decide +kernel)
theorem e_0_7 : ∀ x : CcsReceive, (C0.S x == C7.S x) = true := forall_of_points CcsReceive.points_complete _ (by decide +kernel)
theorem e_0_8 : ∀ x : CcsReceive, (C0.S x == C8.S x) = true := forall_of_points CcsReceive.points_complete _ (by decide +kernel)
