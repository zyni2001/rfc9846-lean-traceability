import Domains
set_option maxHeartbeats 400000
theorem exists_of_index {D : Type} (p : D → Bool) (l : List D) (k : Nat)
    (h : (l[k]?.map p) = some true) : ∃ x, p x = true := by
  cases e : l[k]? with
  | none => simp [e] at h
  | some a => exact ⟨a, by simpa [e] using h⟩
namespace C0
def S (x : CompatibilityMode) : Bool :=
  let sidOk : Bool :=
    if x.compatMode then
      if x.hasCachedOldSession then
        x.sessionId != .empty
      else
        x.sessionId == .fresh32
    else
      if x.hasCachedOldSession then
        x.sessionId == .empty || x.sessionId == .cachedValue
      else
        x.sessionId == .empty
  let ccsOk : Bool := !x.compatMode || x.sendsCcs
  sidOk && ccsOk
end C0
namespace C1
/-- Boolean implication. -/
def bImp (p q : Bool) : Bool := !p || q

/-- The client offers a pre-TLS 1.3 (cached) session ID. -/
def offersCachedSession (x : CompatibilityMode) : Bool :=
  x.sessionId == .cachedValue

/-- RFC 9846 §4.2.2 / E.4: client-side mandatory rules on legacy_session_id and
    the dummy change_cipher_spec. The dummy CCS is permitted, not required,
    so `sendsCcs` imposes no constraint. -/
def S (x : CompatibilityMode) : Bool :=
  -- Compatibility mode requires a non-empty legacy_session_id.
  bImp x.compatMode (!(x.sessionId == .empty)) &&
  -- Compatibility mode without offering a cached session requires a new 32-byte value.
  bImp (x.compatMode && !(offersCachedSession x)) (x.sessionId == .fresh32) &&
  -- Outside compatibility mode the legacy_session_id must be zero-length.
  bImp (!x.compatMode) (x.sessionId == .empty)
end C1
namespace C2
def S (x : CompatibilityMode) : Bool :=
  match x.compatMode with
  | false => x.sessionId == CompatibilityMode.SessionId.empty
  | true =>
      x.sendsCcs &&
      (x.sessionId != CompatibilityMode.SessionId.empty) &&
      (x.hasCachedOldSession || x.sessionId == CompatibilityMode.SessionId.fresh32)
end C2
namespace C3
/-- Session-ID requirements (RFC 9846 §4.2.2 legacy_session_id, with E.4). -/
def sessionIdOk (x : CompatibilityMode) : Bool :=
  if x.compatMode then
    if x.hasCachedOldSession then
      !(x.sessionId == CompatibilityMode.SessionId.empty)
    else
      x.sessionId == CompatibilityMode.SessionId.fresh32
  else
    if x.hasCachedOldSession then
      true
    else
      x.sessionId == CompatibilityMode.SessionId.empty

/-- Dummy change_cipher_spec requirement (RFC 9846 Appendix E.4).
    In compatibility mode the client sends it; outside that mode sending is permitted. -/
def ccsOk (x : CompatibilityMode) : Bool :=
  if x.compatMode then x.sendsCcs else true

/-- S x = true iff the client's behavior violates no mandatory rule of RFC 9846. -/
def S (x : CompatibilityMode) : Bool :=
  sessionIdOk x && ccsOk x
end C3
namespace C4
/-- RFC 8446 §4.2.2 legacy_session_id mandatory rules.
    Compatibility mode: MUST be non-empty; a client not offering the cached
    pre-1.3 session MUST send a new 32-byte value (cachedValue, which is
    permitted by the SHOULD, or fresh32). Otherwise: MUST be zero-length.
    Sending the cached value outside compatibility mode violates the MUST,
    which overrides the SHOULD. -/
def sessionIdConforms (x : CompatibilityMode) : Bool :=
  if x.compatMode then
    x.sessionId == .cachedValue || x.sessionId == .fresh32
  else
    x.sessionId == .empty

/-- RFC 8446 Appendix E.4: in compatibility mode the client sends the dummy
    change_cipher_spec record (before the second flight, or right after the
    first ClientHello when offering early data). Outside the mode it is
    permitted but not required. -/
def ccsConforms (x : CompatibilityMode) : Bool :=
  if x.compatMode then x.sendsCcs else true

def S (x : CompatibilityMode) : Bool :=
  sessionIdConforms x && ccsConforms x
end C4
namespace C5
/-- legacy_session_id rules from RFC 9846 §4.2.2 and Appendix E.4. -/
def sessionIdOk (x : CompatibilityMode) : Bool :=
  if x.compatMode then
    if x.hasCachedOldSession then
      !(x.sessionId == .empty)
    else
      x.sessionId == .fresh32
  else
    if x.hasCachedOldSession then
      true
    else
      x.sessionId == .empty

/-- Dummy change_cipher_spec rule from RFC 9846 Appendix E.4. -/
def ccsOk (x : CompatibilityMode) : Bool :=
  if x.compatMode then x.sendsCcs else true

def S (x : CompatibilityMode) : Bool :=
  sessionIdOk x && ccsOk x
end C5
namespace C6
def sessionIdConforms (x : CompatibilityMode) : Bool :=
  if x.compatMode then
    if x.hasCachedOldSession then
      x.sessionId != CompatibilityMode.SessionId.empty
    else
      x.sessionId == CompatibilityMode.SessionId.fresh32
  else
    if x.hasCachedOldSession then
      true
    else
      x.sessionId == CompatibilityMode.SessionId.empty

def S (x : CompatibilityMode) : Bool :=
  sessionIdConforms x
end C6
namespace C7
def S (x : CompatibilityMode) : Bool :=
  let sessionOk :=
    if x.compatMode then
      x.sessionId != .empty && (x.hasCachedOldSession || x.sessionId == .fresh32)
    else
      x.hasCachedOldSession || x.sessionId == .empty
  let ccsOk := !x.compatMode || x.sendsCcs
  sessionOk && ccsOk
end C7
namespace C8
def sessionIdOk (x : CompatibilityMode) : Bool :=
  if x.compatMode then
    (not (x.sessionId == CompatibilityMode.SessionId.empty)) &&
    (x.hasCachedOldSession || x.sessionId == CompatibilityMode.SessionId.fresh32)
  else
    x.sessionId == CompatibilityMode.SessionId.empty

def ccsOk (x : CompatibilityMode) : Bool :=
  if x.compatMode then x.sendsCcs else true

def S (x : CompatibilityMode) : Bool :=
  sessionIdOk x && ccsOk x
end C8
theorem e_3_5 : ∀ x : CompatibilityMode, (C3.S x == C5.S x) = true := forall_of_points CompatibilityMode.points_complete _ (by decide +kernel)
theorem e_3_7 : ∀ x : CompatibilityMode, (C3.S x == C7.S x) = true := forall_of_points CompatibilityMode.points_complete _ (by decide +kernel)
theorem e_2_8 : ∀ x : CompatibilityMode, (C2.S x == C8.S x) = true := forall_of_points CompatibilityMode.points_complete _ (by decide +kernel)
theorem n_0_1 : ∃ x : CompatibilityMode, (C0.S x != C1.S x) = true := exists_of_index _ CompatibilityMode.points 10 (by decide +kernel)
theorem n_0_2 : ∃ x : CompatibilityMode, (C0.S x != C2.S x) = true := exists_of_index _ CompatibilityMode.points 10 (by decide +kernel)
theorem n_0_3 : ∃ x : CompatibilityMode, (C0.S x != C3.S x) = true := exists_of_index _ CompatibilityMode.points 12 (by decide +kernel)
theorem n_0_4 : ∃ x : CompatibilityMode, (C0.S x != C4.S x) = true := exists_of_index _ CompatibilityMode.points 10 (by decide +kernel)
theorem n_0_6 : ∃ x : CompatibilityMode, (C0.S x != C6.S x) = true := exists_of_index _ CompatibilityMode.points 12 (by decide +kernel)
theorem n_1_2 : ∃ x : CompatibilityMode, (C1.S x != C2.S x) = true := exists_of_index _ CompatibilityMode.points 18 (by decide +kernel)
theorem n_1_3 : ∃ x : CompatibilityMode, (C1.S x != C3.S x) = true := exists_of_index _ CompatibilityMode.points 10 (by decide +kernel)
theorem n_1_4 : ∃ x : CompatibilityMode, (C1.S x != C4.S x) = true := exists_of_index _ CompatibilityMode.points 18 (by decide +kernel)
theorem n_1_6 : ∃ x : CompatibilityMode, (C1.S x != C6.S x) = true := exists_of_index _ CompatibilityMode.points 10 (by decide +kernel)
theorem n_2_3 : ∃ x : CompatibilityMode, (C2.S x != C3.S x) = true := exists_of_index _ CompatibilityMode.points 10 (by decide +kernel)
theorem n_2_4 : ∃ x : CompatibilityMode, (C2.S x != C4.S x) = true := exists_of_index _ CompatibilityMode.points 19 (by decide +kernel)
theorem n_2_6 : ∃ x : CompatibilityMode, (C2.S x != C6.S x) = true := exists_of_index _ CompatibilityMode.points 10 (by decide +kernel)
theorem n_3_4 : ∃ x : CompatibilityMode, (C3.S x != C4.S x) = true := exists_of_index _ CompatibilityMode.points 10 (by decide +kernel)
theorem n_3_6 : ∃ x : CompatibilityMode, (C3.S x != C6.S x) = true := exists_of_index _ CompatibilityMode.points 20 (by decide +kernel)
theorem n_4_6 : ∃ x : CompatibilityMode, (C4.S x != C6.S x) = true := exists_of_index _ CompatibilityMode.points 10 (by decide +kernel)
