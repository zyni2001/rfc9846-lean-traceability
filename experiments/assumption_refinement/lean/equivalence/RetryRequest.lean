import Domains
set_option maxHeartbeats 400000
theorem exists_of_index {D : Type} (p : D → Bool) (l : List D) (k : Nat)
    (h : (l[k]?.map p) = some true) : ∃ x, p x = true := by
  cases e : l[k]? with
  | none => simp [e] at h
  | some a => exact ⟨a, by simpa [e] using h⟩
namespace C0
def S (x : RetryRequest) : Bool :=
  let noChange : Bool :=
    !x.hasCookie && x.keyShare == RetryRequest.KeyShare.absent
  let needIllegal : Bool :=
    !x.echoMatches || !x.suiteOffered ||
    x.keyShare == RetryRequest.KeyShare.alreadyShared ||
    x.keyShare == RetryRequest.KeyShare.notOffered || noChange
  let needUnexpected : Bool := x.secondRetry
  let mustNotContinue : Bool :=
    x.version != RetryRequest.Version.tls13 || needIllegal || needUnexpected
  match x.reaction with
  | .sendsSecondHello => !mustNotContinue
  | .abortNoAlert => mustNotContinue
  | .abortIllegalParameter => mustNotContinue && !needUnexpected
  | .abortUnexpectedMessage => mustNotContinue && !needIllegal
  | .abortMissingExtension => mustNotContinue && !needIllegal && !needUnexpected
  | .abortOtherAlert => mustNotContinue && !needIllegal && !needUnexpected
end C0
namespace C1
def implies (p q : Bool) : Bool := !p || q

def mustAbortWith (r a : RetryRequest.Reaction) : Bool :=
  r == a || r == RetryRequest.Reaction.abortNoAlert

def mayAbort (r : RetryRequest.Reaction) : Bool :=
  r != RetryRequest.Reaction.sendsSecondHello

def S (x : RetryRequest) : Bool :=
  let v := x.«version»
  let k := x.«keyShare»
  let r := x.«reaction»
  let noChange := !x.«hasCookie» && k == RetryRequest.KeyShare.absent
  let keyFault := k == RetryRequest.KeyShare.alreadyShared || k == RetryRequest.KeyShare.notOffered
  let verFault := v != RetryRequest.Version.tls13
  let faulty := verFault || keyFault || noChange || !x.«suiteOffered» || !x.«echoMatches» || x.«secondRetry»
  implies (v == RetryRequest.Version.absent)
    (mustAbortWith r RetryRequest.Reaction.abortMissingExtension) &&
  implies (v == RetryRequest.Version.other) (mayAbort r) &&
  implies keyFault
    (mustAbortWith r RetryRequest.Reaction.abortIllegalParameter) &&
  implies noChange
    (mustAbortWith r RetryRequest.Reaction.abortIllegalParameter) &&
  implies (!x.«suiteOffered»)
    (mustAbortWith r RetryRequest.Reaction.abortIllegalParameter) &&
  implies (!x.«echoMatches»)
    (mustAbortWith r RetryRequest.Reaction.abortIllegalParameter) &&
  implies x.«secondRetry»
    (mustAbortWith r RetryRequest.Reaction.abortUnexpectedMessage) &&
  implies (!faulty) (r == RetryRequest.Reaction.sendsSecondHello)
end C1
namespace C2
/-- Alerts that the RFC requires by name ("abort ... with an X alert") in this situation. -/
def namedAlerts (x : RetryRequest) : List RetryRequest.Reaction :=
  (if x.secondRetry then [.abortUnexpectedMessage] else []) ++
  (if !x.suiteOffered then [.abortIllegalParameter] else []) ++
  (if !x.echoMatches then [.abortIllegalParameter] else []) ++
  (if x.keyShare == .alreadyShared || x.keyShare == .notOffered then
     [.abortIllegalParameter] else []) ++
  (if !x.hasCookie && x.keyShare != .offeredWithoutShare then
     [.abortIllegalParameter] else [])

/-- The client is forbidden to send a second ClientHello: a named abort applies,
    or the version cannot be determined as TLS 1.3. -/
def mustNotContinue (x : RetryRequest) : Bool :=
  !(namedAlerts x).isEmpty || x.version != .tls13

def S (x : RetryRequest) : Bool :=
  match x.reaction with
  | .sendsSecondHello =>
      (namedAlerts x).isEmpty && x.version == .tls13
  | r =>
      mustNotContinue x &&
        (namedAlerts x).all (fun n => r == n || r == .abortNoAlert)
end C2
namespace C3
/-- RFC 6.2: "abort with an X alert" means the implementation MUST send X if it sends
    any alert, so an abort conforms iff it sends no alert or exactly X. -/
def abortWithAlertOrNone (a r : RetryRequest.Reaction) : Bool :=
  r == a || r == RetryRequest.Reaction.abortNoAlert

/-- Some mandatory rule of RFC 8446 section 4.2.4 / 4.2.2 / 4.2.3 / 4.2.1 requires aborting. -/
def mustAbort (x : RetryRequest) : Bool :=
  x.secondRetry
  || x.keyShare == RetryRequest.KeyShare.alreadyShared
  || x.keyShare == RetryRequest.KeyShare.notOffered
  || !x.echoMatches
  || !x.suiteOffered
  || (x.keyShare == RetryRequest.KeyShare.absent && !x.hasCookie)
  || x.version == RetryRequest.Version.other
  || x.version == RetryRequest.Version.absent

def S (x : RetryRequest) : Bool :=
  let r := x.reaction
  let illegal := abortWithAlertOrNone RetryRequest.Reaction.abortIllegalParameter r
  if mustAbort x then
    (!x.secondRetry || abortWithAlertOrNone RetryRequest.Reaction.abortUnexpectedMessage r)
    && (!(x.keyShare == RetryRequest.KeyShare.alreadyShared
          || x.keyShare == RetryRequest.KeyShare.notOffered) || illegal)
    && (x.echoMatches || illegal)
    && (x.suiteOffered || illegal)
    && (!(x.keyShare == RetryRequest.KeyShare.absent && !x.hasCookie) || illegal)
    && (x.version != RetryRequest.Version.other || illegal)
    && (x.version != RetryRequest.Version.absent
        || r == RetryRequest.Reaction.abortMissingExtension
        || r == RetryRequest.Reaction.abortNoAlert)
  else
    r == RetryRequest.Reaction.sendsSecondHello
end C3
namespace C4
def illegalCond (x : RetryRequest) : Bool :=
  !x.echoMatches
    || !x.suiteOffered
    || x.keyShare == .alreadyShared
    || x.keyShare == .notOffered
    || (x.keyShare == .absent && !x.hasCookie)

def versionBad (x : RetryRequest) : Bool :=
  x.version == .absent || x.version == .other

def mustAbort (x : RetryRequest) : Bool :=
  x.secondRetry || illegalCond x || versionBad x

def abortOk (x : RetryRequest) (r : RetryRequest.Reaction) : Bool :=
  if x.secondRetry && illegalCond x then
    r == .abortNoAlert
  else if x.secondRetry then
    r == .abortUnexpectedMessage || r == .abortNoAlert
  else if illegalCond x then
    r == .abortIllegalParameter || r == .abortNoAlert
  else
    r != .sendsSecondHello

def S (x : RetryRequest) : Bool :=
  if mustAbort x then
    abortOk x x.reaction
  else
    x.reaction == .sendsSecondHello
end C4
namespace C5
/-- Alerts the RFC names with "MUST abort ... with X" for this situation. -/
def mandatedAlerts (x : RetryRequest) : List RetryRequest.Reaction :=
  let ip := RetryRequest.Reaction.abortIllegalParameter
  let uu := RetryRequest.Reaction.abortUnexpectedMessage
  (if x.echoMatches then [] else [ip]) ++
  (if x.suiteOffered then [] else [ip]) ++
  (match x.keyShare with
    | RetryRequest.KeyShare.alreadyShared => [ip]
    | RetryRequest.KeyShare.notOffered => [ip]
    | _ => []) ++
  (if x.keyShare == RetryRequest.KeyShare.absent && !x.hasCookie then [ip] else []) ++
  (if x.secondRetry then [uu] else [])

/-- The client may not continue: a named alert is mandated, or the version is not
    TLS 1.3 (no version can be determined, or the selected version was not offered). -/
def mustAbort (x : RetryRequest) : Bool :=
  x.version != RetryRequest.Version.tls13 || !(mandatedAlerts x).isEmpty

/-- The reaction is an abort that meets every named alert. Sending no alert is always
    allowed, because "abort with X" only requires X if an alert is sent. -/
def abortCompliant (x : RetryRequest) : Bool :=
  x.reaction != RetryRequest.Reaction.sendsSecondHello &&
    (x.reaction == RetryRequest.Reaction.abortNoAlert ||
      (mandatedAlerts x).all (fun a => a == x.reaction))

def S (x : RetryRequest) : Bool :=
  if mustAbort x then abortCompliant x
  else x.reaction == RetryRequest.Reaction.sendsSecondHello
end C5
namespace C6
def illegalOnly (r : RetryRequest.Reaction) : Bool :=
  r == .abortIllegalParameter || r == .abortNoAlert

def unexpectedOnly (r : RetryRequest.Reaction) : Bool :=
  r == .abortUnexpectedMessage || r == .abortNoAlert

def S (x : RetryRequest) : Bool :=
  let noChange : Bool :=
    !x.hasCookie && (x.keyShare == .absent || x.keyShare == .alreadyShared)
  let illegalTrigger : Bool :=
    !x.echoMatches || !x.suiteOffered || noChange ||
    x.keyShare == .alreadyShared || x.keyShare == .notOffered
  let mustAbort : Bool :=
    illegalTrigger || x.secondRetry || x.version != .tls13
  if mustAbort then
    x.reaction != .sendsSecondHello &&
    (!illegalTrigger || illegalOnly x.reaction) &&
    (!x.secondRetry || unexpectedOnly x.reaction)
  else
    x.reaction == .sendsSecondHello
end C6
namespace C7
/-- Mandatory abort with "illegal_parameter": echo mismatch, cipher suite not offered (4.2.3),
    key_share already shared or not offered (4.2.4, 4.3.8), or a HelloRetryRequest that
    changes nothing (no key_share and no cookie). -/
def helloRetryMustIllegal (x : RetryRequest) : Bool :=
  (!x.echoMatches) || (!x.suiteOffered)
  || (x.keyShare == .alreadyShared) || (x.keyShare == .notOffered)
  || ((x.keyShare == .absent) && (!x.hasCookie))

/-- Mandatory abort with "unexpected_message": a second HelloRetryRequest (4.2.4). -/
def helloRetryMustUnexpected (x : RetryRequest) : Bool :=
  x.secondRetry

/-- The client must abort (cannot continue) when the version is not TLS 1.3 (4.2.4). -/
def helloRetryVersionBad (x : RetryRequest) : Bool :=
  !(x.version == .tls13)

/-- Some abort is mandatory. -/
def helloRetryMustAbort (x : RetryRequest) : Bool :=
  helloRetryMustIllegal x || helloRetryMustUnexpected x || helloRetryVersionBad x

/-- S x = true iff the client's reaction violates no mandatory rule. -/
def S (x : RetryRequest) : Bool :=
  if !(helloRetryMustAbort x) then
    (x.reaction == .sendsSecondHello)
  else
    (!(x.reaction == .sendsSecondHello))
    && ((!(helloRetryMustIllegal x)) || (x.reaction == .abortIllegalParameter) || (x.reaction == .abortNoAlert))
    && ((!(helloRetryMustUnexpected x)) || (x.reaction == .abortUnexpectedMessage) || (x.reaction == .abortNoAlert))
end C7
namespace C8
/-- Reaction `r` satisfies "abort the handshake with an `a` alert" (RFC 9846 §6.2):
    if any alert is sent it must be `a`; sending no alert is allowed. -/
def abortsWith (a r : RetryRequest.Reaction) : Bool :=
  match r with
  | .abortNoAlert => true
  | _ => r == a

/-- Reaction `r` continues with a second ClientHello. -/
def isSendSecond (r : RetryRequest.Reaction) : Bool :=
  match r with
  | .sendsSecondHello => true
  | _ => false

/-- The HRR would not change the ClientHello: no new key share and no cookie. -/
def wouldNotChange (x : RetryRequest) : Bool :=
  match x.keyShare, x.hasCookie with
  | .absent, false => true
  | _, _ => false

/-- supported_versions is absent from the HRR. -/
def versionAbsent (x : RetryRequest) : Bool :=
  match x.version with
  | .absent => true
  | _ => false

/-- supported_versions selects a value that was not offered. -/
def versionOther (x : RetryRequest) : Bool :=
  match x.version with
  | .other => true
  | _ => false

/-- The selected group is already in the ClientHello's key_share, or is not in supported_groups. -/
def keyShareRejected (x : RetryRequest) : Bool :=
  match x.keyShare with
  | .alreadyShared => true
  | .notOffered => true
  | _ => false

def S (x : RetryRequest) : Bool :=
  let r := x.reaction
  let illegalReq := versionOther x || !x.echoMatches || !x.suiteOffered ||
                    keyShareRejected x || wouldNotChange x
  let unexpectedReq := x.secondRetry
  let missingReq := versionAbsent x
  let mustAbort := illegalReq || unexpectedReq || missingReq
  (!illegalReq || abortsWith .abortIllegalParameter r) &&
  (!unexpectedReq || abortsWith .abortUnexpectedMessage r) &&
  (!missingReq || !isSendSecond r) &&
  (mustAbort || isSendSecond r)
end C8
theorem e_0_2 : ∀ x : RetryRequest, (C0.S x == C2.S x) = true := forall_of_points RetryRequest.points_complete _ (by decide +kernel)
theorem e_0_4 : ∀ x : RetryRequest, (C0.S x == C4.S x) = true := forall_of_points RetryRequest.points_complete _ (by decide +kernel)
theorem e_0_5 : ∀ x : RetryRequest, (C0.S x == C5.S x) = true := forall_of_points RetryRequest.points_complete _ (by decide +kernel)
theorem e_0_6 : ∀ x : RetryRequest, (C0.S x == C6.S x) = true := forall_of_points RetryRequest.points_complete _ (by decide +kernel)
theorem e_0_7 : ∀ x : RetryRequest, (C0.S x == C7.S x) = true := forall_of_points RetryRequest.points_complete _ (by decide +kernel)
theorem n_0_1 : ∃ x : RetryRequest, (C0.S x != C1.S x) = true := exists_of_index _ RetryRequest.points 1 (by decide +kernel)
theorem n_0_3 : ∃ x : RetryRequest, (C0.S x != C3.S x) = true := exists_of_index _ RetryRequest.points 1 (by decide +kernel)
theorem n_0_8 : ∃ x : RetryRequest, (C0.S x != C8.S x) = true := exists_of_index _ RetryRequest.points 854 (by decide +kernel)
theorem n_1_3 : ∃ x : RetryRequest, (C1.S x != C3.S x) = true := exists_of_index _ RetryRequest.points 854 (by decide +kernel)
theorem n_1_8 : ∃ x : RetryRequest, (C1.S x != C8.S x) = true := exists_of_index _ RetryRequest.points 1 (by decide +kernel)
theorem n_3_8 : ∃ x : RetryRequest, (C3.S x != C8.S x) = true := exists_of_index _ RetryRequest.points 1 (by decide +kernel)
