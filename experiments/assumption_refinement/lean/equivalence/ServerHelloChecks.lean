import Domains
set_option maxHeartbeats 400000
theorem exists_of_index {D : Type} (p : D → Bool) (l : List D) (k : Nat)
    (h : (l[k]?.map p) = some true) : ∃ x, p x = true := by
  cases e : l[k]? with
  | none => simp [e] at h
  | some a => exact ⟨a, by simpa [e] using h⟩
namespace C0
/-- A reaction satisfies a mandatory "abort with alert `a`" rule when the client aborts
    and, if it sends any alert, that alert is `a` (RFC 9846 §6.2). -/
def allowsAbortWith (r : ServerHelloChecks.Reaction) (a : ServerHelloChecks.Reaction) : Bool :=
  r == a || r == .abortNoAlert

/-- Situations in which a mandatory rule requires abort with `protocol_version`
    (§4.2.3 legacy_version; §4.3.1 and E.1: absent extension means a pre-1.3 version
    that a TLS 1.3-only client does not support). -/
def needsProtocolVersion (x : ServerHelloChecks) : Bool :=
  x.version == .absent || (x.version == .tls13 && x.legacyVersion != .v0303)

/-- Situations in which a mandatory rule requires abort with `illegal_parameter`
    (§4.3.1 unoffered or pre-1.3 version; §4.2.3 session id echo, unoffered cipher suite,
    and nonzero compression in a TLS 1.3 ServerHello). -/
def needsIllegalParameter (x : ServerHelloChecks) : Bool :=
  x.version == .other
  || !x.suiteOffered
  || !x.echoMatches
  || (x.version == .tls13 && !x.compressionZero)

/-- `S x = true` iff the client's reaction violates no mandatory rule of RFC 9846. -/
def S (x : ServerHelloChecks) : Bool :=
  (!needsProtocolVersion x || allowsAbortWith x.reaction .abortProtocolVersion) &&
  (!needsIllegalParameter x || allowsAbortWith x.reaction .abortIllegalParameter)
end C0
namespace C1
/-- Sec. 6.2: "abort the handshake with an X alert" means the implementation MUST send
    alert X if it sends any alert, so sending X or sending no alert both conform. -/
def abortOk (r a : ServerHelloChecks.Reaction) : Bool :=
  r == a || r == ServerHelloChecks.Reaction.abortNoAlert

def S (x : ServerHelloChecks) : Bool :=
  -- A1 (4.2.3): TLS 1.3 ServerHello with legacy_version ≠ 0x0303 → abort, protocol_version
  (!(x.«version» == ServerHelloChecks.Version.tls13 &&
      !(x.«legacyVersion» == ServerHelloChecks.LegacyVersion.v0303))
    || abortOk x.«reaction» ServerHelloChecks.Reaction.abortProtocolVersion) &&
  -- A2 (4.2.3): legacy_session_id_echo mismatch → abort, illegal_parameter
  (x.«echoMatches»
    || abortOk x.«reaction» ServerHelloChecks.Reaction.abortIllegalParameter) &&
  -- A3 (4.2.3): cipher suite not offered → abort, illegal_parameter
  (x.«suiteOffered»
    || abortOk x.«reaction» ServerHelloChecks.Reaction.abortIllegalParameter) &&
  -- A4 (4.2.3): TLS 1.3 ServerHello with nonzero compression method → abort, illegal_parameter
  (!(x.«version» == ServerHelloChecks.Version.tls13 && !x.«compressionZero»)
    || abortOk x.«reaction» ServerHelloChecks.Reaction.abortIllegalParameter) &&
  -- A5 (E.1, 4.3.1): no supported_versions, so the chosen version is unsupported → abort, protocol_version
  (!(x.«version» == ServerHelloChecks.Version.absent)
    || abortOk x.«reaction» ServerHelloChecks.Reaction.abortProtocolVersion) &&
  -- A6 (4.3.1 and E.1): selected version not offered (illegal_parameter)
  -- and not supported (protocol_version); both apply, so only abortNoAlert satisfies them
  (!(x.«version» == ServerHelloChecks.Version.other)
    || (abortOk x.«reaction» ServerHelloChecks.Reaction.abortIllegalParameter
        && abortOk x.«reaction» ServerHelloChecks.Reaction.abortProtocolVersion))
end C1
namespace C2
def illegalParameterRequired (x : ServerHelloChecks) : Bool :=
  !x.echoMatches || !x.suiteOffered
    || (x.version == .tls13 && !x.compressionZero)
    || x.version == .other

def protocolVersionRequired (x : ServerHelloChecks) : Bool :=
  x.version == .absent || (x.version == .tls13 && x.legacyVersion != .v0303)

def abortRequired (x : ServerHelloChecks) : Bool :=
  illegalParameterRequired x || protocolVersionRequired x

def S (x : ServerHelloChecks) : Bool :=
  match x.reaction with
  | .continues => !abortRequired x
  | .abortNoAlert => true
  | .abortIllegalParameter => !protocolVersionRequired x
  | .abortProtocolVersion => !illegalParameterRequired x
  | .abortOtherAlert => !abortRequired x
end C2
namespace C3
def legacyWrong (x : ServerHelloChecks) : Bool :=
  !(x.legacyVersion == ServerHelloChecks.LegacyVersion.v0303)

/-- Mandatory abort with protocol_version:
    4.2.3 (TLS 1.3 ServerHello with legacy_version ≠ 0x0303) and
    E.1 (supported_versions absent, so the selected pre-1.3 version is unsupported). -/
def mustProtocolVersion (x : ServerHelloChecks) : Bool :=
  match x.version with
  | .absent => true
  | .tls13 => legacyWrong x
  | .other => false

/-- Mandatory abort with illegal_parameter:
    4.3.1 (selected version not offered or prior to TLS 1.3),
    4.2.3 (session id echo mismatch, unoffered cipher suite, and,
    for TLS 1.3 ServerHellos, compression byte ≠ 0). -/
def mustIllegalParameter (x : ServerHelloChecks) : Bool :=
  let versionRule : Bool :=
    match x.version with
    | .other => true
    | _ => false
  let compressionRule : Bool :=
    match x.version with
    | .tls13 => !x.compressionZero
    | _ => false
  versionRule || compressionRule || !x.echoMatches || !x.suiteOffered

/-- S x = true iff the client's behavior violates no mandatory rule.
    No mandatory abort: any reaction conforms.
    Otherwise the client must abort, and its alert must be the required one
    or none (RFC 6.2); if two different alerts are required, only none conforms. -/
def S (x : ServerHelloChecks) : Bool :=
  let pv := mustProtocolVersion x
  let ip := mustIllegalParameter x
  if !(pv || ip) then true
  else if x.reaction == ServerHelloChecks.Reaction.abortNoAlert then true
  else if pv && ip then false
  else if pv then x.reaction == ServerHelloChecks.Reaction.abortProtocolVersion
  else x.reaction == ServerHelloChecks.Reaction.abortIllegalParameter
end C3
namespace C4
def protocolVersionRequired (x : ServerHelloChecks) : Bool :=
  x.version == .absent || (x.version == .tls13 && x.legacyVersion != .v0303)

def illegalParameterRequired (x : ServerHelloChecks) : Bool :=
  x.version == .other || !x.echoMatches || !x.suiteOffered
    || (x.version == .tls13 && !x.compressionZero)

def S (x : ServerHelloChecks) : Bool :=
  let pv := protocolVersionRequired x
  let ip := illegalParameterRequired x
  if !pv && !ip then true
  else if pv && ip then x.reaction == .abortNoAlert
  else if pv then x.reaction == .abortProtocolVersion || x.reaction == .abortNoAlert
  else x.reaction == .abortIllegalParameter || x.reaction == .abortNoAlert
end C4
namespace C5
/-- An abort conforms to a rule requiring alert `a` iff it sends no alert or sends exactly `a`
    (RFC 9846 6.2: "MUST send alert X if it sends any alert"). -/
def mayAbortWith (r a : ServerHelloChecks.Reaction) : Bool :=
  r == a || r == .abortNoAlert

def S (x : ServerHelloChecks) : Bool :=
  let r := x.reaction
  -- 4.2.3: TLS 1.3 ServerHello with legacy_version ≠ 0x0303 MUST abort with protocol_version
  let legacyRule :=
    !(x.version == .tls13 && x.legacyVersion != .v0303) || mayAbortWith r .abortProtocolVersion
  -- 4.2.3: mismatched legacy_session_id_echo MUST abort with illegal_parameter
  let echoRule := x.echoMatches || mayAbortWith r .abortIllegalParameter
  -- 4.2.3: unoffered cipher_suite MUST abort with illegal_parameter
  let suiteRule := x.suiteOffered || mayAbortWith r .abortIllegalParameter
  -- 4.2.3: TLS 1.3 ServerHello with nonzero legacy_compression_method MUST abort with illegal_parameter
  let compressionRule :=
    !(x.version == .tls13 && !x.compressionZero) || mayAbortWith r .abortIllegalParameter
  -- 4.3.1: supported_versions selecting an unoffered or pre-1.3 version MUST abort with illegal_parameter
  let otherVersionRule := !(x.version == .other) || mayAbortWith r .abortIllegalParameter
  -- E.1: no supported_versions means the server chose an unsupported version: protocol_version
  let absentVersionRule := !(x.version == .absent) || mayAbortWith r .abortProtocolVersion
  legacyRule && echoRule && suiteRule && compressionRule && otherVersionRule && absentVersionRule
end C5
namespace C6
-- An abort with alert `alert` conforms iff it sends that alert or sends no alert (RFC 9846 Section 6.2).
def abortOk (alert r : ServerHelloChecks.Reaction) : Bool :=
  r == alert || r == .abortNoAlert

-- Each conjunct is one mandatory clause; it holds when its trigger is absent or the reaction conforms.
def S (x : ServerHelloChecks) : Bool :=
  let r := x.reaction
  -- 4.3.1: a selected version not offered or prior to TLS 1.3 (here: any value other than 0x0304) => abort with illegal_parameter
  (x.version != .other || abortOk .abortIllegalParameter r) &&
  -- E.1 / 4.3.1: a selected version not supported (no supported_versions => TLS 1.2 or below chosen) => abort with protocol_version
  (x.version != .absent || abortOk .abortProtocolVersion r) &&
  -- 4.1.3: TLS 1.3 ServerHello with legacy_version != 0x0303 => abort with protocol_version
  ((x.version != .tls13 || x.legacyVersion == .v0303) || abortOk .abortProtocolVersion r) &&
  -- 4.1.3: legacy_session_id_echo mismatch => abort with illegal_parameter
  (x.echoMatches || abortOk .abortIllegalParameter r) &&
  -- 4.1.3: cipher suite not offered => abort with illegal_parameter
  (x.suiteOffered || abortOk .abortIllegalParameter r) &&
  -- 4.1.3: legacy_compression_method != 0 in a TLS 1.3 ServerHello => abort with illegal_parameter
  (x.compressionZero || abortOk .abortIllegalParameter r)
end C6
namespace C7
/-- r is a permitted reaction when the RFC requires aborting with alert `a`:
    an endpoint that sends any alert must send `a`, and sending no alert is allowed. -/
def abortsWithOnly (a r : ServerHelloChecks.Reaction) : Bool :=
  r == a || r == ServerHelloChecks.Reaction.abortNoAlert

/-- material implication on Bool -/
def imp (p q : Bool) : Bool :=
  !p || q

def S (x : ServerHelloChecks) : Bool :=
  let r := x.reaction
  let isTLS13 := x.version == ServerHelloChecks.Version.tls13
  let isAbsent := x.version == ServerHelloChecks.Version.absent
  let isOther := x.version == ServerHelloChecks.Version.other
  -- 4.2.3: a TLS 1.3 ServerHello with legacy_version ≠ 0x0303 MUST abort with protocol_version
  imp (isTLS13 && x.legacyVersion != ServerHelloChecks.LegacyVersion.v0303)
      (abortsWithOnly ServerHelloChecks.Reaction.abortProtocolVersion r) &&
  -- E.1: the chosen version (from legacy_version) is unsupported, so MUST abort with protocol_version
  imp isAbsent
      (abortsWithOnly ServerHelloChecks.Reaction.abortProtocolVersion r) &&
  -- 4.3.1: supported_versions selects a version not offered, so MUST abort with illegal_parameter
  imp isOther
      (abortsWithOnly ServerHelloChecks.Reaction.abortIllegalParameter r) &&
  -- 4.2.3: legacy_session_id_echo mismatch MUST abort with illegal_parameter
  imp (!x.echoMatches)
      (abortsWithOnly ServerHelloChecks.Reaction.abortIllegalParameter r) &&
  -- 4.2.3: cipher_suite not offered MUST abort with illegal_parameter
  imp (!x.suiteOffered)
      (abortsWithOnly ServerHelloChecks.Reaction.abortIllegalParameter r) &&
  -- 4.2.3: TLS 1.3 ServerHello with legacy_compression_method ≠ 0 MUST abort with illegal_parameter
  imp (isTLS13 && !x.compressionZero)
      (abortsWithOnly ServerHelloChecks.Reaction.abortIllegalParameter r) &&
  -- 4.3.8: server_share must be in a group the client sent a share for, so the client cannot continue
  imp (!x.groupShared)
      (r != ServerHelloChecks.Reaction.continues)
end C7
namespace C8
/-- The alerts that the RFC mandates for this situation, one entry per triggered rule. -/
def requiredAlerts (x : ServerHelloChecks) : List ServerHelloChecks.Reaction :=
  (if x.version == .absent then [.abortProtocolVersion] else [])
  ++ (if x.version == .other then [.abortIllegalParameter] else [])
  ++ (if x.version == .tls13 && x.legacyVersion != .v0303 then [.abortProtocolVersion] else [])
  ++ (if !x.echoMatches then [.abortIllegalParameter] else [])
  ++ (if !x.suiteOffered then [.abortIllegalParameter] else [])
  ++ (if !x.compressionZero then [.abortIllegalParameter] else [])
  ++ (if !x.groupShared then [.abortIllegalParameter] else [])

/-- True iff the client's reaction violates no mandatory rule of RFC 9846 here. -/
def S (x : ServerHelloChecks) : Bool :=
  let req := requiredAlerts x
  if req.isEmpty then true
  else if x.reaction == .abortNoAlert then true
  else if x.reaction == .abortIllegalParameter && req.all (fun r => r == .abortIllegalParameter) then true
  else if x.reaction == .abortProtocolVersion && req.all (fun r => r == .abortProtocolVersion) then true
  else false
end C8
theorem e_0_2 : ∀ x : ServerHelloChecks, (C0.S x == C2.S x) = true := forall_of_points ServerHelloChecks.points_complete _ (by decide +kernel)
theorem e_0_3 : ∀ x : ServerHelloChecks, (C0.S x == C3.S x) = true := forall_of_points ServerHelloChecks.points_complete _ (by decide +kernel)
theorem e_0_4 : ∀ x : ServerHelloChecks, (C0.S x == C4.S x) = true := forall_of_points ServerHelloChecks.points_complete _ (by decide +kernel)
theorem e_0_5 : ∀ x : ServerHelloChecks, (C0.S x == C5.S x) = true := forall_of_points ServerHelloChecks.points_complete _ (by decide +kernel)
theorem n_0_1 : ∃ x : ServerHelloChecks, (C0.S x != C1.S x) = true := exists_of_index _ ServerHelloChecks.points 481 (by decide +kernel)
theorem n_0_6 : ∃ x : ServerHelloChecks, (C0.S x != C6.S x) = true := exists_of_index _ ServerHelloChecks.points 62 (by decide +kernel)
theorem n_0_7 : ∃ x : ServerHelloChecks, (C0.S x != C7.S x) = true := exists_of_index _ ServerHelloChecks.points 310 (by decide +kernel)
theorem n_0_8 : ∃ x : ServerHelloChecks, (C0.S x != C8.S x) = true := exists_of_index _ ServerHelloChecks.points 62 (by decide +kernel)
theorem n_1_6 : ∃ x : ServerHelloChecks, (C1.S x != C6.S x) = true := exists_of_index _ ServerHelloChecks.points 62 (by decide +kernel)
theorem n_1_7 : ∃ x : ServerHelloChecks, (C1.S x != C7.S x) = true := exists_of_index _ ServerHelloChecks.points 310 (by decide +kernel)
theorem n_1_8 : ∃ x : ServerHelloChecks, (C1.S x != C8.S x) = true := exists_of_index _ ServerHelloChecks.points 62 (by decide +kernel)
theorem n_6_7 : ∃ x : ServerHelloChecks, (C6.S x != C7.S x) = true := exists_of_index _ ServerHelloChecks.points 62 (by decide +kernel)
theorem n_6_8 : ∃ x : ServerHelloChecks, (C6.S x != C8.S x) = true := exists_of_index _ ServerHelloChecks.points 72 (by decide +kernel)
theorem n_7_8 : ∃ x : ServerHelloChecks, (C7.S x != C8.S x) = true := exists_of_index _ ServerHelloChecks.points 62 (by decide +kernel)
