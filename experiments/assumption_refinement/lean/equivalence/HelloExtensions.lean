import Domains
set_option maxHeartbeats 400000
theorem exists_of_index {D : Type} (p : D → Bool) (l : List D) (k : Nat)
    (h : (l[k]?.map p) = some true) : ∃ x, p x = true := by
  cases e : l[k]? with
  | none => simp [e] at h
  | some a => exact ⟨a, by simpa [e] using h⟩
namespace C0
def S (x : HelloExtensions) : Bool :=
  -- MUST NOT have two extensions of the same type
  let noDuplicates : Bool := !x.duplicateType
  -- pre_shared_key MUST be the last extension
  let pskIsLast : Bool := !x.pskNotLast
  -- MUST send psk_key_exchange_modes if it offers pre_shared_key
  let pskModesPresent : Bool := !x.preSharedKey || x.pskModes
  -- Section 9.2 applies only to a ClientHello attempting TLS 1.3
  let mandatoryPair : Bool :=
    !x.supportedVersions ||
      ((x.preSharedKey || (x.signatureAlgorithms && x.supportedGroups)) &&
        (x.supportedGroups == x.keyShare))
  noDuplicates && pskIsLast && pskModesPresent && mandatoryPair
end C0
namespace C1
def mpImp (a b : Bool) : Bool := !a || b

def S (x : HelloExtensions) : Bool :=
  -- 1. supported_versions REQUIRED in every ClientHello (§9.2)
  mpImp true x.supportedVersions &&
  -- 2. attempting TLS 1.3 without PSK => signature_algorithms and supported_groups (§9.2)
  mpImp x.supportedVersions (mpImp (!x.preSharedKey) (x.signatureAlgorithms && x.supportedGroups)) &&
  -- 3. attempting TLS 1.3, supported_groups => key_share (§9.2)
  mpImp (x.supportedVersions && x.supportedGroups) x.keyShare &&
  -- 4. attempting TLS 1.3, key_share => supported_groups ("vice versa", §9.2)
  mpImp (x.supportedVersions && x.keyShare) x.supportedGroups &&
  -- 5. pre_shared_key offered => psk_key_exchange_modes MUST be provided (§4.3.9)
  mpImp x.preSharedKey x.pskModes &&
  -- 6. pre_shared_key present => it MUST be the last extension (§4.3)
  mpImp x.preSharedKey (!x.pskNotLast) &&
  -- 7. no two extensions of the same type in the block (§4.3)
  mpImp true (!x.duplicateType)
end C1
namespace C2
def S (x : HelloExtensions) : Bool :=
  -- R1 (§9.2): supported_versions is REQUIRED for all ClientHello
  x.supportedVersions &&
  -- R2 (§9.2): without pre_shared_key, signature_algorithms AND supported_groups MUST be present
  (x.preSharedKey || (x.signatureAlgorithms && x.supportedGroups)) &&
  -- R3 (§9.2): supported_groups present iff key_share present (empty key_share list allowed)
  (x.supportedGroups == x.keyShare) &&
  -- R4 (§4.3.9): offering pre_shared_key MUST be accompanied by psk_key_exchange_modes
  (!x.preSharedKey || x.pskModes) &&
  -- R5 (§4.3.11): pre_shared_key MUST be the last extension
  !x.pskNotLast &&
  -- R6 (§4.3): no two extensions of the same type in a block
  !x.duplicateType
end C2
namespace C3
def S (x : HelloExtensions) : Bool :=
  -- supported_versions is REQUIRED in every ClientHello
  x.supportedVersions &&
  -- no two extensions of the same type
  !x.duplicateType &&
  -- pre_shared_key MUST be the last extension
  !x.pskNotLast &&
  -- a client offering pre_shared_key MUST send psk_key_exchange_modes
  (!x.preSharedKey || x.pskModes) &&
  -- without PSK, signature_algorithms and supported_groups MUST be present
  (x.preSharedKey || (x.signatureAlgorithms && x.supportedGroups)) &&
  -- supported_groups MUST be accompanied by key_share, and vice versa
  (x.supportedGroups == x.keyShare)
end C3
namespace C4
def S (x : HelloExtensions) : Bool :=
  -- supported_versions is REQUIRED for all ClientHello messages
  x.supportedVersions &&
  -- no two extensions in the block may share a type
  !x.duplicateType &&
  -- pre_shared_key MUST be the last extension
  !x.pskNotLast &&
  -- offering pre_shared_key MUST be accompanied by psk_key_exchange_modes
  (!x.preSharedKey || x.pskModes) &&
  -- without pre_shared_key, signature_algorithms and supported_groups MUST be present
  (x.preSharedKey || (x.signatureAlgorithms && x.supportedGroups)) &&
  -- supported_groups MUST be accompanied by key_share, and vice versa
  (x.supportedGroups == x.keyShare)
end C4
namespace C5
def S (x : HelloExtensions) : Bool :=
  !x.duplicateType && !x.pskNotLast &&
  (!x.preSharedKey || x.pskModes) &&
  (!x.supportedVersions ||
    ((x.preSharedKey || (x.signatureAlgorithms && x.supportedGroups)) &&
     (x.supportedGroups == x.keyShare)))
end C5
namespace C6
def S (x : HelloExtensions) : Bool :=
  x.supportedVersions &&
  (x.preSharedKey || (x.signatureAlgorithms && x.supportedGroups)) &&
  (x.supportedGroups == x.keyShare) &&
  (!x.preSharedKey || x.pskModes) &&
  !x.pskNotLast &&
  !x.duplicateType
end C6
namespace C7
-- Client-side conformance of the ClientHello extension set (RFC 9846).
-- S x = true iff the client's ClientHello violates no mandatory rule
-- (R0–R5 above, with their stated exceptions and scopes).
def S (x : HelloExtensions) : Bool :=
  -- R0: supported_versions is REQUIRED for all ClientHello messages.
  x.supportedVersions
  -- R1: without pre_shared_key, signature_algorithms and supported_groups MUST both be present.
  && (x.preSharedKey || (x.signatureAlgorithms && x.supportedGroups))
  -- R2: supported_groups present iff key_share present (both directions).
  && (x.supportedGroups == x.keyShare)
  -- R3: offering pre_shared_key requires psk_key_exchange_modes.
  && (!x.preSharedKey || x.pskModes)
  -- R4: pre_shared_key MUST be last (no extension follows it).
  && !x.pskNotLast
  -- R5: no two extensions in the block may share a type.
  && !x.duplicateType
end C7
theorem e_2_3 : ∀ x : HelloExtensions, (C2.S x == C3.S x) = true := forall_of_points HelloExtensions.points_complete _ (by decide +kernel)
theorem e_2_4 : ∀ x : HelloExtensions, (C2.S x == C4.S x) = true := forall_of_points HelloExtensions.points_complete _ (by decide +kernel)
theorem e_0_5 : ∀ x : HelloExtensions, (C0.S x == C5.S x) = true := forall_of_points HelloExtensions.points_complete _ (by decide +kernel)
theorem e_2_6 : ∀ x : HelloExtensions, (C2.S x == C6.S x) = true := forall_of_points HelloExtensions.points_complete _ (by decide +kernel)
theorem e_2_7 : ∀ x : HelloExtensions, (C2.S x == C7.S x) = true := forall_of_points HelloExtensions.points_complete _ (by decide +kernel)
theorem n_0_1 : ∃ x : HelloExtensions, (C0.S x != C1.S x) = true := exists_of_index _ HelloExtensions.points 0 (by decide +kernel)
theorem n_0_2 : ∃ x : HelloExtensions, (C0.S x != C2.S x) = true := exists_of_index _ HelloExtensions.points 0 (by decide +kernel)
theorem n_1_2 : ∃ x : HelloExtensions, (C1.S x != C2.S x) = true := exists_of_index _ HelloExtensions.points 242 (by decide +kernel)
