import Domains
set_option maxHeartbeats 400000
theorem exists_of_index {D : Type} (p : D → Bool) (l : List D) (k : Nat)
    (h : (l[k]?.map p) = some true) : ∃ x, p x = true := by
  cases e : l[k]? with
  | none => simp [e] at h
  | some a => exact ⟨a, by simpa [e] using h⟩
namespace C0
def S (x : SecondClientHello) : Bool :=
  let keyShareOk : Bool :=
    if x.retryHasKeyShare then
      x.keyShare == SecondClientHello.KeyShare.singleForSelected
    else
      x.keyShare == SecondClientHello.KeyShare.unchanged
  let cookieOk : Bool :=
    if x.retryHasCookie then
      x.cookie == SecondClientHello.Cookie.copied
    else
      x.cookie == SecondClientHello.Cookie.absent
  let retryRequiresChange : Bool := x.retryHasKeyShare || x.retryHasCookie
  x.sameRandom && x.sameSessionId && x.sameSuites && keyShareOk && cookieOk && retryRequiresChange
end C0
namespace C1
/-- Boolean implication: `bimp a b` means `a → b`. -/
def bimp (a b : Bool) : Bool := !a || b

def S (x : SecondClientHello) : Bool :=
  -- HRR had key_share ⇒ key_share replaced by single entry for selected group
  bimp x.retryHasKeyShare (x.keyShare == .singleForSelected) &&
  -- HRR had no key_share ⇒ key_share list unchanged
  bimp (!x.retryHasKeyShare) (x.keyShare == .unchanged) &&
  -- HRR had cookie ⇒ cookie contents copied
  bimp x.retryHasCookie (x.cookie == .copied) &&
  -- HRR had no cookie ⇒ no cookie added
  bimp (!x.retryHasCookie) (x.cookie == .absent) &&
  -- random, legacy_session_id, cipher_suites unchanged
  x.sameRandom && x.sameSessionId && x.sameSuites &&
  -- no key_share and no cookie in HRR ⇒ client MUST abort (no second ClientHello)
  !(!x.retryHasKeyShare && !x.retryHasCookie)
end C1
namespace C2
def S (x : SecondClientHello) : Bool :=
  -- Rule 2: key_share is replaced by one entry for the selected group iff the HRR had key_share;
  -- otherwise it must be unchanged.
  let keyShareOk :=
    if x.retryHasKeyShare then
      x.keyShare == SecondClientHello.KeyShare.singleForSelected
    else
      x.keyShare == SecondClientHello.KeyShare.unchanged
  -- Rule 3: the cookie is copied iff the HRR carried one; otherwise it is absent.
  let cookieOk :=
    if x.retryHasCookie then
      x.cookie == SecondClientHello.Cookie.copied
    else
      x.cookie == SecondClientHello.Cookie.absent
  -- Rule 1: random, legacy_session_id, and cipher_suites must be unchanged.
  -- Rule 4: paddingChanged is permitted in either state, so it is not checked.
  x.sameRandom && x.sameSessionId && x.sameSuites && keyShareOk && cookieOk
end C2
namespace C3
def S (x : SecondClientHello) : Bool :=
  let randomOk : Bool := x.sameRandom
  let sessionOk : Bool := x.sameSessionId
  let suitesOk : Bool := x.sameSuites
  let keyShareOk : Bool :=
    if x.retryHasKeyShare then
      x.keyShare == .singleForSelected
    else
      x.keyShare == .unchanged
  let cookieOk : Bool :=
    if x.retryHasCookie then
      x.cookie == .copied
    else
      x.cookie == .absent
  randomOk && sessionOk && suitesOk && keyShareOk && cookieOk
end C3
namespace C4
def S (x : SecondClientHello) : Bool :=
  let keyShareOk : Bool :=
    if x.retryHasKeyShare then x.keyShare == .singleForSelected
    else x.keyShare == .unchanged
  let cookieOk : Bool :=
    if x.retryHasCookie then x.cookie == .copied
    else x.cookie == .absent
  x.sameRandom && x.sameSessionId && x.sameSuites && keyShareOk && cookieOk
end C4
namespace C5
def S (x : SecondClientHello) : Bool :=
  (x.retryHasKeyShare || x.retryHasCookie) &&
  x.sameRandom && x.sameSessionId && x.sameSuites &&
  (if x.retryHasKeyShare
   then x.keyShare == SecondClientHello.KeyShare.singleForSelected
   else x.keyShare == SecondClientHello.KeyShare.unchanged) &&
  (if x.retryHasCookie
   then x.cookie == SecondClientHello.Cookie.copied
   else x.cookie == SecondClientHello.Cookie.absent)
end C5
namespace C6
def S (x : SecondClientHello) : Bool :=
  (x.sameRandom && x.sameSessionId && x.sameSuites) &&
  (if x.retryHasKeyShare then x.keyShare == .singleForSelected
   else x.keyShare == .unchanged) &&
  (if x.retryHasCookie then x.cookie == .copied
   else x.cookie == .absent)
end C6
namespace C7
/-- key_share rule: if the HelloRetryRequest supplied key_share, the client MUST replace the
    list with one entry for the selected group; otherwise the list MUST be unchanged. -/
def keyShareOk (x : SecondClientHello) : Bool :=
  if x.retryHasKeyShare then
    x.keyShare == SecondClientHello.KeyShare.singleForSelected
  else
    x.keyShare == SecondClientHello.KeyShare.unchanged

/-- cookie rule: if the HelloRetryRequest supplied a cookie, the client MUST copy its contents;
    otherwise the client MUST NOT include a cookie. -/
def cookieOk (x : SecondClientHello) : Bool :=
  if x.retryHasCookie then
    x.cookie == SecondClientHello.Cookie.copied
  else
    x.cookie == SecondClientHello.Cookie.absent

/-- The HelloRetryRequest triggers a change to the ClientHello. Otherwise the client MUST abort
    with illegal_parameter instead of sending a second ClientHello. -/
def triggersChange (x : SecondClientHello) : Bool :=
  x.retryHasKeyShare || x.retryHasCookie

/-- Mandatory rules: random, legacy_session_id, and cipher_suites are not on the list of
    permitted modifications, so they must be unchanged. The padding change is optional and
    is not constrained. -/
def S (x : SecondClientHello) : Bool :=
  x.sameRandom && x.sameSessionId && x.sameSuites
    && keyShareOk x && cookieOk x && triggersChange x
end C7
namespace C8
def S (x : SecondClientHello) : Bool :=
  x.sameRandom && x.sameSessionId && x.sameSuites &&
  (if x.retryHasKeyShare
   then x.keyShare == SecondClientHello.KeyShare.singleForSelected
   else x.keyShare == SecondClientHello.KeyShare.unchanged) &&
  (if x.retryHasCookie
   then x.cookie == SecondClientHello.Cookie.copied
   else x.cookie == SecondClientHello.Cookie.absent)
end C8
theorem e_0_1 : ∀ x : SecondClientHello, (C0.S x == C1.S x) = true := forall_of_points SecondClientHello.points_complete _ (by decide +kernel)
theorem e_2_3 : ∀ x : SecondClientHello, (C2.S x == C3.S x) = true := forall_of_points SecondClientHello.points_complete _ (by decide +kernel)
theorem e_2_4 : ∀ x : SecondClientHello, (C2.S x == C4.S x) = true := forall_of_points SecondClientHello.points_complete _ (by decide +kernel)
theorem e_0_5 : ∀ x : SecondClientHello, (C0.S x == C5.S x) = true := forall_of_points SecondClientHello.points_complete _ (by decide +kernel)
theorem e_2_6 : ∀ x : SecondClientHello, (C2.S x == C6.S x) = true := forall_of_points SecondClientHello.points_complete _ (by decide +kernel)
theorem e_0_7 : ∀ x : SecondClientHello, (C0.S x == C7.S x) = true := forall_of_points SecondClientHello.points_complete _ (by decide +kernel)
theorem e_2_8 : ∀ x : SecondClientHello, (C2.S x == C8.S x) = true := forall_of_points SecondClientHello.points_complete _ (by decide +kernel)
theorem n_0_2 : ∃ x : SecondClientHello, (C0.S x != C2.S x) = true := exists_of_index _ SecondClientHello.points 126 (by decide +kernel)
