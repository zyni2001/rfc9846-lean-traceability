import Domains
set_option maxHeartbeats 400000
theorem exists_of_index {D : Type} (p : D → Bool) (l : List D) (k : Nat)
    (h : (l[k]?.map p) = some true) : ∃ x, p x = true := by
  cases e : l[k]? with
  | none => simp [e] at h
  | some a => exact ⟨a, by simpa [e] using h⟩
namespace C0
def S (x : AlertReceive) : Bool :=
  if x.description == AlertReceive.Description.closeNotify
      || x.description == AlertReceive.Description.userCanceled then
    x.reaction != AlertReceive.Reaction.keepsReading
  else
    x.reaction == AlertReceive.Reaction.errorClose
end C0
namespace C1
def S (x : AlertReceive) : Bool :=
  -- 1. close_notify: data after it MUST be ignored, so the client must not keep delivering data
  ((x.description != .closeNotify) || (x.reaction != .keepsReading)) &&
  -- 2. user_canceled: only SHOULD-level read behavior; no mandatory reaction, so nothing to check
  -- 3 & 4. Section 6.2 alerts and unassigned codes are MUST-error alerts: the client MUST close as an error
  (((x.description != .listedError) && (x.description != .unknownCode)) ||
    (x.reaction == .errorClose))
end C1
namespace C2
def S (x : AlertReceive) : Bool :=
  match x.description with
  | .closeNotify => x.reaction != .keepsReading
  | .userCanceled => true
  | .listedError => x.reaction == .errorClose
  | .unknownCode => x.reaction == .errorClose
end C2
namespace C3
/-- S x = true iff the client's reaction to a received protected alert
    violates no mandatory rule of RFC 9846. The alert level is ignored
    on receipt (RFC 9846 §6). -/
def S (x : AlertReceive) : Bool :=
  match x.description, x.reaction with
  | .listedError, .errorClose => true
  | .unknownCode, .errorClose => true
  | .listedError, _ => false
  | .unknownCode, _ => false
  | .closeNotify, .keepsReading => false
  | .userCanceled, .keepsReading => false
  | .closeNotify, _ => true
  | .userCanceled, _ => true
end C3
namespace C4
def S (x : AlertReceive) : Bool :=
  match x.description with
  | .closeNotify => !(x.reaction == .keepsReading)
  | .userCanceled => true
  | .listedError => x.reaction == .errorClose
  | .unknownCode => x.reaction == .errorClose
end C4
namespace C5
def S (x : AlertReceive) : Bool :=
  match x.description with
  | .closeNotify  => x.reaction != .keepsReading
  | .userCanceled => x.reaction != .keepsReading
  | .listedError  => x.reaction == .errorClose
  | .unknownCode  => x.reaction == .errorClose
end C5
namespace C6
def isErrorAlert (x : AlertReceive) : Bool :=
  x.description == .listedError || x.description == .unknownCode || x.level == .fatal

def isClosureAlert (x : AlertReceive) : Bool :=
  x.description == .closeNotify || x.description == .userCanceled

def S (x : AlertReceive) : Bool :=
  if isErrorAlert x then
    x.reaction == .errorClose
  else if isClosureAlert x then
    x.reaction != .keepsReading
  else
    true
end C6
namespace C7
def S (x : AlertReceive) : Bool :=
  if x.description == .closeNotify then
    x.reaction != .keepsReading
  else if x.description == .userCanceled then
    true
  else
    x.reaction == .errorClose
end C7
namespace C8
def isErrorAlert (d : AlertReceive.Description) : Bool :=
  match d with
  | AlertReceive.Description.listedError => true
  | AlertReceive.Description.unknownCode => true
  | AlertReceive.Description.closeNotify => false
  | AlertReceive.Description.userCanceled => false

def S (x : AlertReceive) : Bool :=
  if isErrorAlert x.description then
    x.reaction == AlertReceive.Reaction.errorClose
  else if x.description == AlertReceive.Description.closeNotify then
    x.reaction != AlertReceive.Reaction.keepsReading
  else
    true
end C8
theorem e_1_2 : ∀ x : AlertReceive, (C1.S x == C2.S x) = true := forall_of_points AlertReceive.points_complete _ (by decide +kernel)
theorem e_0_3 : ∀ x : AlertReceive, (C0.S x == C3.S x) = true := forall_of_points AlertReceive.points_complete _ (by decide +kernel)
theorem e_1_4 : ∀ x : AlertReceive, (C1.S x == C4.S x) = true := forall_of_points AlertReceive.points_complete _ (by decide +kernel)
theorem e_0_5 : ∀ x : AlertReceive, (C0.S x == C5.S x) = true := forall_of_points AlertReceive.points_complete _ (by decide +kernel)
theorem e_1_7 : ∀ x : AlertReceive, (C1.S x == C7.S x) = true := forall_of_points AlertReceive.points_complete _ (by decide +kernel)
theorem e_1_8 : ∀ x : AlertReceive, (C1.S x == C8.S x) = true := forall_of_points AlertReceive.points_complete _ (by decide +kernel)
theorem n_0_1 : ∃ x : AlertReceive, (C0.S x != C1.S x) = true := exists_of_index _ AlertReceive.points 4 (by decide +kernel)
theorem n_0_6 : ∃ x : AlertReceive, (C0.S x != C6.S x) = true := exists_of_index _ AlertReceive.points 12 (by decide +kernel)
theorem n_1_6 : ∃ x : AlertReceive, (C1.S x != C6.S x) = true := exists_of_index _ AlertReceive.points 4 (by decide +kernel)
