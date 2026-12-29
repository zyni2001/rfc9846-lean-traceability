module
public import Domains
public import tls.Connection
public meta import Domains
public meta import tls.Connection
import all tls.Alerts
import all tls.Client
import all tls.ClientComp
import all tls.Config
import all tls.Connection
import all tls.Connection.Driver
import all tls.Connection.State
import all tls.KeySchedule
import all tls.Messages
import all tls.Messages.Authentication
import all tls.Messages.ClientHello
import all tls.Messages.Extensions
import all tls.Messages.HelloChecks
import all tls.Messages.KeyExchange
import all tls.Messages.Session
import all tls.Messages.Validation
import all tls.Records.Input
import all tls.Records.Keys
import all tls.Records.Output
import all tls.Records.Protection
import all tls.Wire
import all tls.Wire.Presentation

/-!
# The Axiom model on the shared domains

`model x` is true when the pinned model can exhibit behavior `x`. Nearly every definition below builds
concrete messages and states and *runs* Axiom's own functions on them. Two are transcriptions, because running them
needs a server signature or a completed handshake. `refine/bridge.py` records the grade of each one.

Situation variables that the model does not represent are ignored. Client policy variables that it does
not represent restrict the model to the policy it follows.
-/

namespace Bridge

open Spec Spec.TlsConn Spec.Tlsext Spec.TlsClient

/-- Both groups offered, a share for X25519 only, so that a retry can ask for the other group. -/
meta def cfg : Config :=
  ⟨[NamedGroup.X25519MLKEM768, NamedGroup.x25519], [NamedGroup.x25519], [SignatureScheme.ed25519], [], [97],
    by decide, by decide, by decide, by simp, by decide⟩

meta def base : State := { cfg, rng := Rng.empty }

/-- Run a client program with fixed draws, up to its end or its next receive. -/
meta def stub {α : Type} : Nat → ClientComp α → Except Failure (Option α)
  | _, .pure a => .ok (some a)
  | _, .awaitMessage _ _ => .ok none
  | n, .action (.draw _ k) next => stub (n + 1) (next (List.replicate k (UInt8.ofNat (n + 1))))
  | n, .action .now next => stub n (next 0)
  | n, .action (.send _) next => stub n (next ())
  | n, .action .sendChangeCipherSpec next => stub n (next ())
  | n, .action (.setReadKeys _) next => stub n (next ())
  | n, .action (.setWriteKeys _) next => stub n (next ())
  | n, .action (.updateReadKeys _) next => stub n (next ())
  | _, .abort reason => .error reason
  | _, .loops => .ok none

/-- Whether the program asks for the compatibility CCS before its first receive or its end. -/
meta def asksCcs {α : Type} : Nat → ClientComp α → Bool
  | n, .action (.draw _ k) next => asksCcs (n + 1) (next (List.replicate k (UInt8.ofNat (n + 1))))
  | n, .action .now next => asksCcs n (next 0)
  | n, .action (.send _) next => asksCcs n (next ())
  | _, .action .sendChangeCipherSpec _ => true
  | n, .action (.setReadKeys _) next => asksCcs n (next ())
  | n, .action (.setWriteKeys _) next => asksCcs n (next ())
  | n, .action (.updateReadKeys _) next => asksCcs n (next ())
  | _, _ => false

meta def hello? : Option Hello := match stub 0 (buildClientHello cfg) with
  | .ok (some (h, _)) => some h
  | _ => none

meta def dummyHello : ClientHello :=
  ⟨0, Vector.replicate 32 0, opaqueOf [] (by decide), ⟨[#v[0, 0]], by decide, by decide⟩, opaqueOf [0] (by decide), none⟩

meta def hello : Hello := hello?.getD ⟨dummyHello, none, []⟩

meta def ext! (t : ExtensionType) (d : List UInt8) : List Extension := (extension t d).toList

/-- A ServerHello or HelloRetryRequest body in wire form. -/
meta def body (version : ProtocolVersion) (random : List UInt8) (sid : List UInt8) (suite : List UInt8)
    (compression : UInt8) (exts : List Extension) : List UInt8 :=
  let block := exts.flatMap Codec.encode
  Codec.encode version ++ random ++ [UInt8.ofNat sid.length] ++ sid ++ suite ++ [compression] ++
    [UInt8.ofNat (block.length / 256), UInt8.ofNat block.length] ++ block

meta def incoming (type : HandshakeType) (bytes : List UInt8) : Option Incoming :=
  (vectorOf? bytes).map fun b => ⟨⟨type, b⟩, true⟩

/-- 0 continue, 1 silent, `100 + n` for alert `n`. -/
meta def code {α : Type} : Except Failure α → Nat
  | .ok _ => 0
  | .error .silent => 1
  | .error (.alert d _) => 100 + d.toNat

meta def codeA {α : Type} : Except AlertDescription α → Nat
  | .ok _ => 0
  | .error d => 100 + d.toNat

meta def sid (hello : Hello) (ok : Bool) : List UInt8 :=
  let s := hello.first.legacy_session_id.items
  if ok then s else s.map (· + 1)

meta def share (g : NamedGroup) (n : Nat) : List UInt8 :=
  Codec.encode g ++ [UInt8.ofNat (n / 256), UInt8.ofNat n] ++ 9 :: List.replicate (n - 1) 0

/-! ## Offers -/

/-- Abstract groups: 0 and 1 are the model's groups, and every other number is a group it does not support. -/
meta def group : Nat → NamedGroup
  | 0 => NamedGroup.X25519MLKEM768 | 1 => NamedGroup.x25519 | n => UInt16.ofNat (n + 0x0100)

/-- A `Config` with these groups exists, and the hello built from it carries exactly these lists. -/
meta def KeyShareOffer.model (x : KeyShareOffer) : Bool :=
  let gs := x.supported.map group
  let ks := x.shares.map group
  if h : (gs ≠ [] ∧ gs ⊆ supportedGroups) ∧ (ks ≠ [] ∧ ks.Sublist gs) then
    let c : Config := ⟨gs, ks, [SignatureScheme.ed25519], [], [97], h.1, h.2, by decide, by simp, by decide⟩
    match stub 0 (buildClientHello c) with
    | .ok (some (h, _)) => offeredGroups h.first == gs && (offeredShares h.first).map (·.group) == ks
    | _ => false
  else false

meta def scheme : Nat → SignatureScheme
  | 0 => SignatureScheme.rsa_pss_rsae_sha256 | 1 => SignatureScheme.rsa_pkcs1_sha256
  | 2 => SignatureScheme.rsa_pkcs1_sha1 | _ => 0x0402

meta def SignatureOffer.model (x : SignatureOffer) : Bool :=
  let ss := x.schemes.map scheme
  if h : ss ≠ [] ∧ ss ⊆ supportedSignatureAlgorithms then
    let c : Config := ⟨[NamedGroup.x25519], [NamedGroup.x25519], ss, [], [97],
      by decide, by decide, h, by simp, by decide⟩
    match makeOffer c (Vector.replicate 32 0) [] [⟨NamedGroup.x25519, opaqueOf [9] (by decide)⟩] none with
    | some (h, _) => offeredSignatureAlgorithms h == ss
    | none => false
  else false

meta def HelloExtensions.model (x : HelloExtensions) : Bool :=
  let types := sentExtensionTypes hello.first
  let has := types.contains
  x == { supportedVersions := has ExtensionType.supported_versions
         signatureAlgorithms := has ExtensionType.signature_algorithms
         supportedGroups := has ExtensionType.supported_groups
         keyShare := has ExtensionType.key_share
         preSharedKey := has ExtensionType.pre_shared_key
         pskModes := has ExtensionType.psk_key_exchange_modes
         pskNotLast := types.dropLast.contains ExtensionType.pre_shared_key
         duplicateType := !decide types.Nodup }

/-! ## Compatibility mode -/

meta def retryBody (hello : Hello) (exts : List Extension) (sidOk suiteOk : Bool) : List UInt8 :=
  body 0x0303 helloRetryRequestRandom.toList (sid hello sidOk) (if suiteOk then [0x13, 0x01] else [0x13, 0x04]) 0 exts

meta def validRetry (hello : Hello) : List UInt8 :=
  retryBody hello (ext! ExtensionType.supported_versions [3, 4] ++ ext! ExtensionType.cookie [0, 1, 7]) true true

/-- The client runs its handshake to the retry: the session ID is a fresh draw and CCS precedes the
second flight. The model has no compatibility selector and no cached session. -/
meta def CompatibilityMode.model (x : CompatibilityMode) : Bool :=
  let fresh := hello.first.legacy_session_id.items == List.replicate 32 2
  let ccs := match handshake cfg with
    | p => resumeWith 0 p
  x.compatMode && fresh && ccs && x.sessionId == .fresh32 && x.sendsCcs
where
  /-- Feed a valid retry to the first receive and look for the CCS request. -/
  resumeWith : Nat → ClientComp Unit → Bool
    | _, .awaitMessage _ next => match incoming HandshakeType.server_hello (validRetry hello) with
      | some m => asksCcs 9 (next m)
      | none => false
    | n, .action (.draw _ k) next => resumeWith (n + 1) (next (List.replicate k (UInt8.ofNat (n + 1))))
    | n, .action (.send _) next => resumeWith n (next ())
    | _, _ => false

/-! ## Hello messages -/

meta def retryCode (hello : Hello) (x : RetryRequest) : Nat :=
  let v := match x.version with
    | .absent => [] | .tls13 => ext! ExtensionType.supported_versions [3, 4]
    | .other => ext! ExtensionType.supported_versions [3, 5]
  let k := match x.keyShare with
    | .absent => []
    | .offeredWithoutShare => ext! ExtensionType.key_share (Codec.encode NamedGroup.X25519MLKEM768)
    | .alreadyShared => ext! ExtensionType.key_share (Codec.encode NamedGroup.x25519)
    | .notOffered => ext! ExtensionType.key_share [0, 23]
  let c := if x.hasCookie then ext! ExtensionType.cookie [0, 1, 7] else []
  let bytes := retryBody hello (v ++ k ++ c) x.echoMatches x.suiteOffered
  match incoming HandshakeType.server_hello bytes with
  | none => 999
  | some m =>
    if x.secondRetry then
      -- In `handshake`, the message after the second ClientHello goes straight to `readServerHello`.
      match Codec.decodeExact (α := ServerHello) (validRetry hello) with
      | some r => match stub 0 (readServerHello { hello with retry := some (r, hello.first) } m) with
        | .ok (some _) => 0 | .ok none => 999 | .error e => code (α := Unit) (.error e)
      | none => 999
    else match readHelloRetryRequest hello m with
      | .error a => 100 + a.toNat
      | .ok (some _) => 0
      | .ok none => match stub 0 (readServerHello hello m) with
        | .ok _ => 999 | .error e => code (α := Unit) (.error e)

meta def RetryRequest.model (hello : Hello) (x : RetryRequest) : Bool :=
  match retryCode hello x with
  | 0 => x.reaction == .sendsSecondHello
  | 1 => x.reaction == .abortNoAlert
  | 147 => x.reaction == .abortIllegalParameter
  | 110 => x.reaction == .abortUnexpectedMessage
  | 209 => x.reaction == .abortMissingExtension
  | 999 => false
  | _ => x.reaction == .abortOtherAlert

meta def serverCode (hello h : Hello) (version : List Extension) (legacy : ProtocolVersion) (sidOk : Bool) (suite : List UInt8)
    (compression : UInt8) (g : NamedGroup) : Nat :=
  let exts := version ++ ext! ExtensionType.key_share (share g (if g == NamedGroup.x25519 then 32 else 1120))
  match incoming HandshakeType.server_hello (body legacy (List.replicate 32 5) (sid hello sidOk) suite compression exts) with
  | none => 999
  | some m => match readHello h m.body.items with
    | .error a => 100 + a.toNat
    | .ok fields => code (checkServerHello h.offer (h.retry.map Prod.fst) m.endsRecord fields)

meta def ServerHelloChecks.model (hello : Hello) (x : ServerHelloChecks) : Bool :=
  let v := match x.version with
    | .absent => [] | .tls13 => ext! ExtensionType.supported_versions [3, 4]
    | .other => ext! ExtensionType.supported_versions [3, 3]
  let legacy := match x.legacyVersion with | .v0303 => 0x0303 | .v0304 => 0x0304 | .vOther => 0x0302
  match serverCode hello hello v legacy x.echoMatches (if x.suiteOffered then [0x13, 0x01] else [0x13, 0x04])
      (if x.compressionZero then 0 else 1) (if x.groupShared then NamedGroup.x25519 else 23) with
  | 0 => x.reaction == .continues
  | 1 => x.reaction == .abortNoAlert
  | 147 => x.reaction == .abortIllegalParameter
  | 170 => x.reaction == .abortProtocolVersion
  | 999 => false
  | _ => x.reaction == .abortOtherAlert

/-- The client's state after a retry with or without a key_share. -/
meta def retried (hello : Hello) (withShare withCookie : Bool) : Option (ServerHello × Hello) :=
  let exts := ext! ExtensionType.supported_versions [3, 4] ++
    (if withShare then ext! ExtensionType.key_share (Codec.encode NamedGroup.X25519MLKEM768) else []) ++
    (if withCookie then ext! ExtensionType.cookie [0, 1, 7] else [])
  match Codec.decodeExact (α := ServerHello) (retryBody hello exts true true) with
  | none => none
  | some r => match stub 40 (buildClientHello2 cfg hello r) with
    | .ok (some (h, _)) => some (r, h)
    | _ => none

meta def HelloAfterRetry.model (hello : Hello) (table : List ((Bool × Bool) × Option (ServerHello × Hello)))
    (x : HelloAfterRetry) : Bool :=
  match (table.lookup (x.retryHadKeyShare, true)).join with
  | none => false
  | some (_, h) =>
    let right := if x.retryHadKeyShare then NamedGroup.X25519MLKEM768 else NamedGroup.x25519
    let wrong := if x.retryHadKeyShare then NamedGroup.x25519 else NamedGroup.X25519MLKEM768
    match serverCode hello h (ext! ExtensionType.supported_versions [3, 4]) 0x0303 true
        (if x.suiteMatches then [0x13, 0x01] else [0x13, 0x02]) 0 (if x.groupMatches then right else wrong) with
    | 0 => x.reaction == .continues
    | 1 => x.reaction == .abortNoAlert
    | 147 => x.reaction == .abortIllegalParameter
    | 999 => false
    | _ => x.reaction == .abortOtherAlert

meta def SecondClientHello.model (table : List ((Bool × Bool) × Option (ServerHello × Hello)))
    (x : SecondClientHello) : Bool :=
  if !x.retryHasKeyShare && !x.retryHasCookie then false else
  match (table.lookup (x.retryHasKeyShare, x.retryHasCookie)).join with
  | none => false
  | some (_, h) =>
    let a := h.first
    let b := h.offer
    let shares := offeredShares b
    let cookie := extensionData b.extensionList ExtensionType.cookie
    let share : SecondClientHello.KeyShare :=
      if shares == offeredShares a then .unchanged
      else if shares.map (·.group) == [NamedGroup.X25519MLKEM768] then .singleForSelected else .otherChange
    x == { retryHasKeyShare := x.retryHasKeyShare, retryHasCookie := x.retryHasCookie
           sameRandom := a.random == b.random
           sameSessionId := a.legacy_session_id.items == b.legacy_session_id.items
           sameSuites := a.cipher_suites.items == b.cipher_suites.items
           keyShare := share
           cookie := match cookie with
             | none => .absent | some [0, 1, 7] => .copied | some _ => .altered
           paddingChanged := (sentExtensionTypes a).contains ExtensionType.padding !=
             (sentExtensionTypes b).contains ExtensionType.padding }

/-! ## Authentication (transcribed) -/

/-- Transcribed from the last lines of `handshake`: `emptyCertificate` when requested, then Finished. -/
meta def ClientCertificate.model (x : ClientCertificate) : Bool :=
  x.sendsFinished && !x.sendsCertificateVerify &&
    x.certificate == if x.requested then .emptyList else .omitted

/-- Transcribed from the order of checks in `verifyServerSignature`; the scheme test runs Axiom's
`schemeIsLegalInCertificateVerify`. -/
meta def SignatureCheck.model (x : SignatureCheck) : Bool :=
  let s := match x.scheme with
    | .modern => SignatureScheme.ed25519 | .pkcs1Sha2 => SignatureScheme.rsa_pkcs1_sha256
    | .sha1Legacy => SignatureScheme.ecdsa_sha1
  x.reaction ==
    if !(schemeIsLegalInCertificateVerify s && x.fitsKey) then .abortIllegalParameter
    else if !x.offered then .abortOtherAlert
    else if !x.verifies then .abortDecryptError else .accepts

/-! ## KeyUpdate -/

meta def KeyUpdateReceive.model (x : KeyUpdateReceive) : Bool :=
  let b : UInt8 := match x.firstByte with | .b0 => 0 | .b1 => 1 | .b2 => 2 | .b255 => 255
  let bytes := match x.bodyLength with | .zero => [] | .one => [b] | .two => [b, 0]
  match vectorOf? (ceiling := 2 ^ 24 - 1) (floor := 0) bytes with
  | none => false
  | some v => match readKeyUpdate ⟨HandshakeType.key_update, v⟩ with
    | .ok false => x.reaction == .updatesNoResponse
    | .ok true => x.reaction == .updatesOwesResponse
    | .error a => if a == AlertDescription.illegal_parameter then x.reaction == .abortIllegalParameter
      else if a == AlertDescription.decode_error then x.reaction == .abortDecodeError
      else x.reaction == .abortOtherAlert

/-- Keys of a fixed traffic secret. -/
meta def keys : TrafficKeys :=
  { secret := ⟨Tls13.chacha20Poly1305Sha256, Vector.replicate _ 7⟩ }

meta def connected : State :=
  { base with stage := .connected, records := { readKeys := some keys, writeKeys := some keys } }

meta def runOp {α : Type} (st : State) (op : AlertOp α) : Option (Except Failure α × State) :=
  let env : Env := ⟨#v[0, 0, 0, 0], 0⟩
  let answers : Answers := fun | .clock => fun _ => 0 | .randomByte => fun _ => 0
  match HostComp.run answers (((op.run).run env).run st) with
  | .done r => some r
  | .loops => none

/-- Decrypt the client's output records and return the inner types and contents. -/
meta def outputs (bytes : List UInt8) : List (UInt8 × List UInt8) := go 4 keys bytes
where
  go : Nat → TrafficKeys → List UInt8 → List (UInt8 × List UInt8)
    | 0, _, _ => []
    | n + 1, k, bytes =>
      if bytes.length < 5 then [] else
      let size := 5 + (bytes.getD 3 0).toNat * 256 + (bytes.getD 4 0).toNat
      if hiv : 8 ≤ k.iv.length then
        match Tlsrecord.unprotect k.secret.suite k.key k.iv hiv k.seq (bytes.take size) with
        | .ok p =>
          let next := if p.type == ContentType.handshake then k.next else { k with seq := k.seq + 1 }
          (p.type, p.content) :: go n next (bytes.drop size)
        | .error _ => [(0, [])]
      else []

/-- Run the write path with and without an owed response. Nothing in the model starts a KeyUpdate of its
own, so no own request can be pending. Without a write, the model sends nothing or answers early. -/
meta def KeyUpdateSend.model (x : KeyUpdateSend) : Bool :=
  let st := { connected with records.owesKeyUpdate := x.owesResponse }
  let op : AlertOp Unit := if x.thenApplicationData then sendApplicationData false [1] else sendKeyUpdate .silent
  let sent := match runOp st op with
    | some (.ok _, st) => (outputs st.transport.output).filterMap fun (t, c) =>
        if t == ContentType.handshake then some c else none
    | _ => [[9]]
  let sends : KeyUpdateSend.Sends := if sent == [] then .nothing
    else if sent == [[24, 0, 0, 1, 0]] then .keyUpdateNotRequested else .keyUpdateRequested
  !x.ownRequestPending && (x.sends == sends || (!x.thenApplicationData && x.sends == .nothing))

/-! ## Records and alerts -/

meta def AlertReceive.model (x : AlertReceive) : Bool :=
  let level : UInt8 := match x.level with | .warning => 1 | .fatal => 2 | .undefined => 77
  let codes : List UInt8 := match x.description with
    | .closeNotify => [0] | .userCanceled => [90] | .unknownCode => [1, 200, 255]
    | .listedError => [10, 20, 22, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 70, 71, 80, 86, 109, 110, 112, 113,
        115, 116, 117, 120]
  codes.all fun d => match runOp connected (receiveAlertRecord false [level, d]) with
    | some (.ok _, st) => if st.receivedClose then x.reaction == .endOfData else x.reaction == .keepsReading
    | some (.error _, _) => x.reaction == .errorClose
    | none => false

/-- Read one server record in a given state. 0 dropped, 1 silent, 2 delivered, `100 + n` alert `n`. -/
meta def readCode (st : State) (input : List UInt8) : Nat :=
  match runOp { st with transport.input := input } readRecord with
  | some (.ok (some .dropped), _) => 0
  | some (.ok (some _), _) => 2
  | some (.error e, _) => code (α := Unit) (.error e)
  | _ => 999

meta def sealed (type : UInt8) (content : List UInt8) (padding : Nat) : List UInt8 :=
  if hiv : 8 ≤ keys.iv.length then
    (Tlsrecord.sealRecord keys.secret.suite keys.key keys.iv hiv 0
      (Tlsrecord.innerPlaintext content type padding)).getD []
  else []

meta def recordCode (contentLength paddingLength : Nat) (type : ProtectedRecord.Type_) : Nat :=
  let t : UInt8 := match type with
    | .handshake => 22 | .alert => 21 | .applicationData => 23 | .changeCipherSpec => 20 | .undefined => 99
  readCode connected (sealed t (List.replicate contentLength 1) paddingLength)

/-- Real records, sealed with the peer's keys and opened by the model, once per situation. -/
meta def recordTable : List ((Nat × Nat × ProtectedRecord.Type_) × Nat) :=
  [0, 1, 2, 100, 16383, 16384, 16385].flatMap fun c => [0, 1, 2, 100].flatMap fun p =>
    ProtectedRecord.Type_.all.map fun t => ((c, p, t), recordCode c p t)

meta def ProtectedRecord.reacts (n : Nat) (r : ProtectedRecord.Reaction) : Bool :=
  match n with
  | 2 => r == .accepts
  | 1 => r == .abortNoAlert
  | 122 => r == .abortRecordOverflow
  | 110 => r == .abortUnexpectedMessage
  | 0 | 999 => false
  | _ => r == .abortOtherAlert

meta def CcsReceive.model (x : CcsReceive) : Bool :=
  let payload : List UInt8 := if x.singleByteOne then [1] else [2]
  let record := if x.isProtected then sealed 20 payload 0 else [20, 3, 3, 0, 1] ++ payload
  let st : State := match x.phase with
    | .awaitingServerHello => { base with stage := .handshake ⟨[HandshakeType.server_hello], fun _ => .pure ()⟩ }
    | .beforeServerFinished =>
      { base with stage := .handshake ⟨[HandshakeType.finished], fun _ => .pure ()⟩, records := { readKeys := some keys } }
    | .afterServerFinished => { connected with records.sentChangeCipherSpec := true }
  match readCode st record with
  | 0 => x.reaction == .drops
  | 1 => x.reaction == .abortNoAlert
  | 110 => x.reaction == .abortUnexpectedMessage
  | 2 | 999 => false
  | _ => x.reaction == .abortOtherAlert

/-! ## Truth vectors

`refine/bridge.py` appends one evaluation per domain below this line and runs the parts in parallel. -/

meta def bits {α : Type} (points : List α) (f : α → Bool) : String :=
  String.ofList (points.map fun x => if f x then '1' else '0')

/-- Each distinct record is sealed and opened once. -/
meta def ProtectedRecord.vector : String :=
  let table := recordTable
  bits ProtectedRecord.points fun x =>
    (table.lookup (x.contentLength, x.paddingLength, x.type)).any (ProtectedRecord.reacts · x.reaction)

/-- The three valid retries, each processed once. A list, so that evaluation cannot delay the work. -/
meta def retries (hello : Hello) : List ((Bool × Bool) × Option (ServerHello × Hello)) :=
  [(true, true), (true, false), (false, true)].map fun (k, c) => ((k, c), retried hello k c)

meta def RetryRequest.vector : String := let h := hello; bits RetryRequest.points (RetryRequest.model h)
meta def ServerHelloChecks.vector : String :=
  let h := hello; bits ServerHelloChecks.points (ServerHelloChecks.model h)
meta def HelloAfterRetry.vector : String :=
  let h := hello; let t := retries h; bits HelloAfterRetry.points (HelloAfterRetry.model h t)
meta def SecondClientHello.vector : String :=
  let t := retries hello; bits SecondClientHello.points (SecondClientHello.model t)

end Bridge
