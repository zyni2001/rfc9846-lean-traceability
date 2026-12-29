import Domains
set_option maxHeartbeats 400000
theorem exists_of_index {D : Type} (p : D → Bool) (l : List D) (k : Nat)
    (h : (l[k]?.map p) = some true) : ∃ x, p x = true := by
  cases e : l[k]? with
  | none => simp [e] at h
  | some a => exact ⟨a, by simpa [e] using h⟩
namespace C0
def S (x : HelloAfterRetry) : Bool :=
  let mustAbortIllegal : Bool :=
    (!x.suiteMatches) || (x.retryHadKeyShare && !x.groupMatches)
  if mustAbortIllegal then
    x.reaction == .abortIllegalParameter || x.reaction == .abortNoAlert
  else
    true
end C0
namespace C1
def mustAbortIllegal (r : HelloAfterRetry.Reaction) : Bool :=
  r == .abortIllegalParameter || r == .abortNoAlert

def S (x : HelloAfterRetry) : Bool :=
  (!(x.suiteMatches == false) || mustAbortIllegal x.reaction) &&
  (!(x.retryHadKeyShare == true && x.groupMatches == false) || mustAbortIllegal x.reaction)
end C1
namespace C2
def mustAbortIllegal (x : HelloAfterRetry) : Bool :=
  !x.suiteMatches || (x.retryHadKeyShare && !x.groupMatches)

def permittedWhenAbortRequired (r : HelloAfterRetry.Reaction) : Bool :=
  match r with
  | .continues => false
  | .abortIllegalParameter => true
  | .abortOtherAlert => false
  | .abortNoAlert => true

def S (x : HelloAfterRetry) : Bool :=
  if mustAbortIllegal x then permittedWhenAbortRequired x.reaction else true
end C2
namespace C3
def S (x : HelloAfterRetry) : Bool :=
  if x.suiteMatches && x.groupMatches then
    x.reaction == HelloAfterRetry.Reaction.continues
  else
    x.reaction == HelloAfterRetry.Reaction.abortIllegalParameter ||
    x.reaction == HelloAfterRetry.Reaction.abortNoAlert
end C3
namespace C4
/-- Conforming reactions to a mandatory "abort the handshake with an
    illegal_parameter alert" rule (RFC 8446 §6.2): the client must abort,
    and if it sends any alert, that alert must be illegal_parameter.
    Sending no alert is permitted. -/
def abortsWithIllegalParameterOrSilently (r : HelloAfterRetry.Reaction) : Bool :=
  r == .abortIllegalParameter || r == .abortNoAlert

def S (x : HelloAfterRetry) : Bool :=
  -- §4.2.3 Server Hello: cipher suite must equal the HelloRetryRequest's.
  let suiteOk : Bool :=
    x.suiteMatches || abortsWithIllegalParameterOrSilently x.reaction
  -- §4.3.8 Key Share: if the HelloRetryRequest had key_share, the server_share
  -- group must equal selected_group.
  let groupOk : Bool :=
    !(x.retryHadKeyShare && !x.groupMatches) ||
      abortsWithIllegalParameterOrSilently x.reaction
  suiteOk && groupOk
end C4
namespace C5
def S (x : HelloAfterRetry) : Bool :=
  if (!x.suiteMatches || !x.groupMatches) then
    x.reaction == HelloAfterRetry.Reaction.abortIllegalParameter ||
    x.reaction == HelloAfterRetry.Reaction.abortNoAlert
  else true
end C5
namespace C6
/-- RFC 6.2: "abort the handshake with an X alert" means the implementation MUST send
    alert X if it sends any alert, so sending no alert at all is also a conforming abort. -/
def abortsWithIllegalParameter (r : HelloAfterRetry.Reaction) : Bool :=
  match r with
  | HelloAfterRetry.Reaction.abortIllegalParameter => true
  | HelloAfterRetry.Reaction.abortNoAlert => true
  | _ => false

/-- S x = true iff the client's reaction violates no mandatory rule of RFC 9846 for this situation. -/
def S (x : HelloAfterRetry) : Bool :=
  -- Mandatory abort: cipher suite mismatch (Sec. 4.2.3) or group mismatch (Sec. 4.3.8,
  -- for both the HRR-had-key_share and no-key_share cases).
  let mustAbort : Bool := !x.suiteMatches || !x.groupMatches
  -- If an abort is mandatory, the reaction must be an illegal_parameter abort (or silent abort).
  -- Otherwise no mandatory rule applies and any reaction conforms.
  !mustAbort || abortsWithIllegalParameter x.reaction
end C6
namespace C7
def S (x : HelloAfterRetry) : Bool :=
  if x.suiteMatches && x.groupMatches then true
  else x.reaction == HelloAfterRetry.Reaction.abortIllegalParameter
    || x.reaction == HelloAfterRetry.Reaction.abortNoAlert
end C7
namespace C8
def S (x : HelloAfterRetry) : Bool :=
  -- Rule 1: cipher_suite must match the HelloRetryRequest.
  let suiteOk : Bool := x.suiteMatches
  -- Rule 2: when the HRR carried key_share, the server_share group must match selected_group.
  let groupOk : Bool := !x.retryHadKeyShare || x.groupMatches
  if suiteOk && groupOk then
    -- No mandatory rule is triggered, so no violation.
    true
  else
    -- A mandatory check failed. The client must abort with illegal_parameter.
    -- Per RFC 6.2, aborting with no alert is allowed; any other alert is not.
    match x.reaction with
    | .continues => false
    | .abortIllegalParameter => true
    | .abortNoAlert => true
    | .abortOtherAlert => false
end C8
theorem e_0_1 : ∀ x : HelloAfterRetry, (C0.S x == C1.S x) = true := forall_of_points HelloAfterRetry.points_complete _ (by decide +kernel)
theorem e_0_2 : ∀ x : HelloAfterRetry, (C0.S x == C2.S x) = true := forall_of_points HelloAfterRetry.points_complete _ (by decide +kernel)
theorem e_0_4 : ∀ x : HelloAfterRetry, (C0.S x == C4.S x) = true := forall_of_points HelloAfterRetry.points_complete _ (by decide +kernel)
theorem e_5_6 : ∀ x : HelloAfterRetry, (C5.S x == C6.S x) = true := forall_of_points HelloAfterRetry.points_complete _ (by decide +kernel)
theorem e_5_7 : ∀ x : HelloAfterRetry, (C5.S x == C7.S x) = true := forall_of_points HelloAfterRetry.points_complete _ (by decide +kernel)
theorem e_0_8 : ∀ x : HelloAfterRetry, (C0.S x == C8.S x) = true := forall_of_points HelloAfterRetry.points_complete _ (by decide +kernel)
theorem n_0_3 : ∃ x : HelloAfterRetry, (C0.S x != C3.S x) = true := exists_of_index _ HelloAfterRetry.points 4 (by decide +kernel)
theorem n_0_5 : ∃ x : HelloAfterRetry, (C0.S x != C5.S x) = true := exists_of_index _ HelloAfterRetry.points 4 (by decide +kernel)
theorem n_3_5 : ∃ x : HelloAfterRetry, (C3.S x != C5.S x) = true := exists_of_index _ HelloAfterRetry.points 13 (by decide +kernel)
