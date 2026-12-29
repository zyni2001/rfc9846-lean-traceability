import Domains
set_option maxHeartbeats 400000
theorem exists_of_index {D : Type} (p : D → Bool) (l : List D) (k : Nat)
    (h : (l[k]?.map p) = some true) : ∃ x, p x = true := by
  cases e : l[k]? with
  | none => simp [e] at h
  | some a => exact ⟨a, by simpa [e] using h⟩
namespace C0
/-- 4.7.3: a receiver of update_requested MUST send its own KeyUpdate with
    update_not_requested prior to sending its next Application Data record. -/
def owesResponseViolated (x : KeyUpdateSend) : Bool :=
  x.owesResponse && x.thenApplicationData &&
    !(x.sends == KeyUpdateSend.Sends.keyUpdateNotRequested)

/-- 4.7.3: until receiving a subsequent KeyUpdate from the peer, the sender MUST NOT
    send another KeyUpdate with request_update set to update_requested. -/
def secondRequestViolated (x : KeyUpdateSend) : Bool :=
  x.ownRequestPending && x.sends == KeyUpdateSend.Sends.keyUpdateRequested

def S (x : KeyUpdateSend) : Bool :=
  !owesResponseViolated x && !secondRequestViolated x
end C0
namespace C1
def owesResponseGuarantee (x : KeyUpdateSend) : Bool :=
  !(x.owesResponse && x.thenApplicationData) || x.sends == .keyUpdateNotRequested

def ownRequestGuarantee (x : KeyUpdateSend) : Bool :=
  !x.ownRequestPending || !(x.sends == .keyUpdateRequested)

def S (x : KeyUpdateSend) : Bool :=
  owesResponseGuarantee x && ownRequestGuarantee x
end C1
namespace C2
/-- Rule 1 (RFC 9846 §4.7.3): owing a response, about to send Application Data,
    and not sending update_not_requested first. -/
def violatesResponseDuty (x : KeyUpdateSend) : Bool :=
  x.owesResponse && x.thenApplicationData &&
    !(x.sends == KeyUpdateSend.Sends.keyUpdateNotRequested)

/-- Rule 2 (RFC 9846 §4.7.3): own update_requested still pending
    and sending another update_requested. -/
def violatesRequestRepeat (x : KeyUpdateSend) : Bool :=
  x.ownRequestPending && x.sends == KeyUpdateSend.Sends.keyUpdateRequested

/-- S x = true iff the behavior violates no mandatory rule of RFC 9846 that
    is expressible in this domain. -/
def S (x : KeyUpdateSend) : Bool :=
  !(violatesResponseDuty x) && !(violatesRequestRepeat x)
end C2
namespace C3
def S (x : KeyUpdateSend) : Bool :=
  -- Rule 1: an owed response must be update_not_requested before Application Data.
  !((x.owesResponse && x.thenApplicationData) && !(x.sends == .keyUpdateNotRequested))
  &&
  -- Rule 2: no update_requested while the client's own request is unanswered.
  !(x.ownRequestPending && (x.sends == .keyUpdateRequested))
end C3
namespace C4
def S (x : KeyUpdateSend) : Bool :=
  -- RFC 9846 4.7.3: if a KeyUpdate with update_requested was received and not yet
  -- answered, the answer (update_not_requested) MUST precede the next Application Data record.
  let unmetResponseObligation :=
    x.owesResponse && x.thenApplicationData &&
      !(x.sends == KeyUpdateSend.Sends.keyUpdateNotRequested)
  -- RFC 9846 4.7.3: while its own update_requested is pending, the sender MUST NOT
  -- send another KeyUpdate with update_requested.
  let repeatedRequest :=
    x.ownRequestPending && (x.sends == KeyUpdateSend.Sends.keyUpdateRequested)
  !(unmetResponseObligation || repeatedRequest)
end C4
namespace C5
def S (x : KeyUpdateSend) : Bool :=
  !(x.ownRequestPending && x.sends == .keyUpdateRequested) &&
  !(x.owesResponse && x.thenApplicationData && !(x.sends == .keyUpdateNotRequested))
end C5
namespace C6
/-- The client owes a response and is about to send Application Data without
    having sent `update_not_requested` first (RFC 9846 §4.7.3). -/
def responseOwed (x : KeyUpdateSend) : Bool :=
  x.owesResponse && x.thenApplicationData &&
    !(x.sends == KeyUpdateSend.Sends.keyUpdateNotRequested)

/-- The client sends `update_requested` while its own earlier request is still
    pending, which §4.7.3 forbids. -/
def repeatedRequest (x : KeyUpdateSend) : Bool :=
  x.ownRequestPending && (x.sends == KeyUpdateSend.Sends.keyUpdateRequested)

def S (x : KeyUpdateSend) : Bool :=
  !(responseOwed x || repeatedRequest x)
end C6
namespace C7
def S (x : KeyUpdateSend) : Bool :=
  -- owed response must be sent (as update_not_requested) before any Application Data
  let responseOk :=
    !(x.owesResponse && x.thenApplicationData) ||
      x.sends == .keyUpdateNotRequested
  -- no second update_requested while our own request is unanswered
  let noRepeatRequest :=
    !(x.ownRequestPending && x.sends == .keyUpdateRequested)
  responseOk && noRepeatRequest
end C7
namespace C8
/-- Breach of §4.7.3 para 2: a response with update_not_requested is owed
    and the next record is Application Data, but the client does not send
    update_not_requested now. -/
def owesResponseBreached (x : KeyUpdateSend) : Bool :=
  x.owesResponse && x.thenApplicationData &&
    !(x.sends == KeyUpdateSend.Sends.keyUpdateNotRequested)

/-- Breach of §4.7.3 para 2 (MUST NOT): a second update_requested is sent
    while the client's own request is still pending. -/
def ownRequestBreached (x : KeyUpdateSend) : Bool :=
  x.ownRequestPending &&
    x.sends == KeyUpdateSend.Sends.keyUpdateRequested

/-- `S x = true` iff the client violates no mandatory rule in the situation `x`. -/
def S (x : KeyUpdateSend) : Bool :=
  !(owesResponseBreached x) && !(ownRequestBreached x)
end C8
theorem e_0_1 : ∀ x : KeyUpdateSend, (C0.S x == C1.S x) = true := forall_of_points KeyUpdateSend.points_complete _ (by decide +kernel)
theorem e_0_2 : ∀ x : KeyUpdateSend, (C0.S x == C2.S x) = true := forall_of_points KeyUpdateSend.points_complete _ (by decide +kernel)
theorem e_0_3 : ∀ x : KeyUpdateSend, (C0.S x == C3.S x) = true := forall_of_points KeyUpdateSend.points_complete _ (by decide +kernel)
theorem e_0_4 : ∀ x : KeyUpdateSend, (C0.S x == C4.S x) = true := forall_of_points KeyUpdateSend.points_complete _ (by decide +kernel)
theorem e_0_5 : ∀ x : KeyUpdateSend, (C0.S x == C5.S x) = true := forall_of_points KeyUpdateSend.points_complete _ (by decide +kernel)
theorem e_0_6 : ∀ x : KeyUpdateSend, (C0.S x == C6.S x) = true := forall_of_points KeyUpdateSend.points_complete _ (by decide +kernel)
theorem e_0_7 : ∀ x : KeyUpdateSend, (C0.S x == C7.S x) = true := forall_of_points KeyUpdateSend.points_complete _ (by decide +kernel)
theorem e_0_8 : ∀ x : KeyUpdateSend, (C0.S x == C8.S x) = true := forall_of_points KeyUpdateSend.points_complete _ (by decide +kernel)
