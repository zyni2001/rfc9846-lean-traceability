module
import all tls.Connection
import all tls.Connection.Driver
import all tls.Connection.State
import all tls.Client
import all tls.ClientComp
import all tls.Alerts
import all tls.Config
import all tls.Random
import all tls.Messages.ClientHello
import all tls.Messages.HelloChecks
import all tls.Messages.KeyExchange
import all tls.Messages.Authentication
import all tls.Messages.Extensions
import all tls.Messages.Session
import all tls.Records.Input
import all tls.Records.Output
import all tls.Records.Keys
import all tls.Records.Protection
import all tls.KeySchedule
import all tls.Wire
import all tls.Wire.Presentation
import all Partial

open Spec.TlsConn Spec.Tlsext Spec.TlsClient Spec.Tlsext.Presentation

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def host {α : Type} : Spec.HostComp α → Nat → α
  | .pure a, _ => a
  | .call .randomByte k, n => host (k (UInt8.ofNat (n * 37 + 11))) (n + 1)
  | .call .clock k, n => host (k 1700000000) n

def runP {α : Type} (p : Spec.PartialComp α) : Option α :=
  match host p 0 with
  | .done a => some a
  | .loops => none

def env : Env := ⟨#v[1,2,3,4], 1700000000⟩

def cfg : Config where
  groups := [NamedGroup.x25519]
  keyShareGroups := [NamedGroup.x25519]
  signatureAlgorithms := [SignatureScheme.ecdsa_secp256r1_sha256]
  anchors := []
  host := [97]
  groups_supported := by decide
  keyShareGroups_sublist := by decide
  signatureAlgorithms_supported := by decide
  anchors_parse := by simp
  host_length := by decide

def dupCfg : Config where
  groups := [NamedGroup.x25519, NamedGroup.x25519]
  keyShareGroups := [NamedGroup.x25519, NamedGroup.x25519]
  signatureAlgorithms := [SignatureScheme.ecdsa_secp256r1_sha256]
  anchors := []
  host := [97]
  groups_supported := by decide
  keyShareGroups_sublist := by decide
  signatureAlgorithms_supported := by decide
  anchors_parse := by simp
  host_length := by decide

def st0 : State := { cfg, rng := Rng.empty }

def runA {α : Type} (op : AlertOp α) (st : State) : Except Failure α × State :=
  match runP ((op.run.run env).run st) with
  | some r => r
  | none => (.error .silent, st)

def runO {α : Type} (op : Op α) (st : State) (d : α) : α × State :=
  match runP ((op.run env).run st) with
  | some r => r
  | none => (d, st)

def errOf {α : Type} : Except AlertDescription α → Option UInt8
  | .ok _ => none
  | .error e => some e

def failOf {α : Type} : Except Failure α → Option (UInt8 × Option UInt16)
  | .ok _ => none
  | .error .silent => some (255, none)
  | .error (.alert d v) => some (d, v)

def V {α : Type} [Codec α] (f c : Nat) (xs : List α) (h : f ≤ (xs.flatMap encode).length ∧ (xs.flatMap encode).length ≤ c := by decide +kernel) : Vec α f c := ⟨xs, h.1, h.2⟩

def rnd : Random := Vector.replicate 32 7
def sid : List UInt8 := List.replicate 32 9
def share : KeyShareEntry := ⟨NamedGroup.x25519, V 1 (2^16-1) (List.replicate 32 5)⟩
def fallback : ClientHello := ⟨0x0303, rnd, V 0 32 [], V 2 (2^16-2) [#v[0x13,1]], V 1 255 [0], none⟩
def ch : ClientHello := ((makeOffer cfg rnd sid [share] none).map (·.1)).getD fallback
def dupCh : ClientHello := ((makeOffer dupCfg rnd sid [share, share] none).map (·.1)).getD fallback
def hello : Hello := ⟨ch, none, [(share, .x25519 (Vector.replicate 32 3))]⟩

def ext (t : UInt16) (d : List UInt8) (h : 0 ≤ (d.flatMap encode).length ∧ (d.flatMap encode).length ≤ 2^16-1 := by decide +kernel) : Extension := ⟨t, ⟨d, h.1, h.2⟩⟩
def sv : Extension := ext 43 [3, 4]
def ks : Extension := ext 51 (encode share)

def fields (v : UInt16) (r : Random) (es : List Extension) : HelloFields :=
  ⟨v, r, sid, CipherSuite.TLS_AES_128_GCM_SHA256, 0, es⟩

def hs (t : UInt8) (b : List UInt8) (h : 0 ≤ (b.flatMap encode).length ∧ (b.flatMap encode).length ≤ 2^24-1 := by decide +kernel) : Handshake := ⟨t, ⟨b, h.1, h.2⟩⟩
def len16 (b : List UInt8) : List UInt8 := encode (UInt16.ofNat b.length) ++ b
def exts (es : List Extension) : List UInt8 := len16 (es.flatMap encode)

def sess : Session := { offer := ch, suite := Spec.Tls13.aes128GcmSha256, sharedSecret := List.replicate 32 1, helloTranscript := [] }

def shBytes (v : UInt16) (r : Random) (es : List Extension) : List UInt8 :=
  encode v ++ r.toList ++ [32] ++ sid ++ [0x13, 0x01, 0] ++ exts es

def secret : Secret := ⟨Spec.Tls13.aes128GcmSha256, Vector.replicate 32 1⟩
def conn : State := { st0 with stage := .connected, records := { readKeys := some { secret }, writeKeys := some { secret }, version := 0x0303 } }
def hsSt (inp : List UInt8) : State := { st0 with stage := .handshake ⟨[2], fun _ => pure ()⟩, transport.input := inp }

theorem legacy_version_accepted : failOf (checkServerHello ch none true (fields 0x0304 rnd [sv, ks])) = none := by decide +kernel
theorem missing_sv_accepted : failOf (checkServerHello ch none true (fields 0x0304 rnd [ks])) = none := by decide +kernel
theorem hrr_not_detected : identifiesRetry 0x0304 helloRetryRequestRandom.toList = false := by decide +kernel
theorem version_echo : failOf (checkServerHello ch none true (fields 0x0100 rnd [ext 43 [3,3], ks])) = some (47, some 0x0100) := by decide +kernel
theorem ext_before_sv : errOf (readHello hello (shBytes 0x0303 rnd [ext 43 [3,3], ext 41 []])) = some 110 := by decide +kernel
theorem unknown_ext : errOf (readEncryptedExtensions sess (hs 8 (exts [ext 0x1234 [], ext 0x1234 []]))) = none := by decide +kernel
def sigext : Extension := ext 13 [0, 2, 4, 3]
theorem cr_context : errOf (readCertificateRequest sess (hs 13 ([1, 1] ++ exts [sigext]))) = none := by decide +kernel
theorem cr_empty_ca : errOf (readCertificateRequest sess (hs 13 ([0] ++ exts [sigext, ext 47 [0, 0]]))) = none := by decide +kernel
theorem cr_sni : errOf (readCertificateRequest sess (hs 13 ([0] ++ exts [sigext, ext 0 []]))) = some 47 := by decide +kernel
theorem ee_srtp : errOf (readEncryptedExtensions sess (hs 8 (exts [ext 14 []]))) = some 47 := by decide +kernel
theorem cert_context : errOf (readCertificateEntries [] [1, 0, 0, 0, 0]) = some 50 := by decide +kernel
theorem dup_groups : offeredGroups dupCh = [0x1d, 0x1d] ∧ (offeredShares dupCh).length = 2 := by decide +kernel
theorem advertised : sentExtensionTypes ch = [10, 35, 22, 23, 13, 43, 45, 51, 0] := by decide +kernel
def ignored (r : Except Failure (Option (ServerClose × Bool))) : Bool := match r with | .ok none => true | _ => false
theorem eof_hidden : errorCode { conn with alerts.serverClose := .atAlert, alerts.lastIgnoredAlert := some 90 } 0 = 5 := by decide +kernel
theorem keys_kept : (runO (markFailed none) conn ()).2.records.writeKeys.isSome = true := by decide +kernel
theorem ku_len : errOf (splitMessage [24] [24, 0, 0, 2, 0, 0]) = some 47 := by decide +kernel
theorem cert_limit : errOf (splitMessage [11] [11, 0, 0x50, 0]) = some 47 := by decide +kernel
theorem ee_limit : errOf (splitMessage [8] [8, 0, 0x75, 0x30]) = some 47 := by decide +kernel
theorem no_empty_frag : (fragments []).length = 0 := by decide +kernel
theorem missing_ks : failOf (checkServerHello ch none true (fields 0x0303 rnd [sv])) = some (47, none) := by decide +kernel
theorem sid_len : errOf (readHello hello (encode (0x0303 : UInt16) ++ rnd.toList ++ [33] ++ List.replicate 33 0)) = some 47 := by decide +kernel
theorem cert_alerts : certificateAlert .unspecified = 80 ∧ certificateAlert .notYetValid = 42 ∧ certificateAlert .signature = 51 := by decide +kernel
theorem retry_order : errOf (checkRetryFields ch none (fields 0x0303 helloRetryRequestRandom [ext 0x1234 [], ext 43 [3,3]])) = some 110 := by decide +kernel

theorem ccs_window : RecordLayer.dropsCCS {} = false ∧ RecordLayer.dropsCCS conn.records = true := by decide +kernel
theorem rec_version : failOf (checkHeader {} ⟨22, 0x0400, 1⟩) = some (255, none) := by decide +kernel
theorem ccs_late : failOf (checkHeader conn.records ⟨20, 0x0303, 1⟩) = none := by decide +kernel
theorem early_alert_version : ((appendRecord 21 none st0 [2, 10]).map (·.transport.output)) = some [21, 3, 1, 0, 2, 2, 10] := by decide +kernel
theorem empty_cert_syntax : errOf (decodeField opaque<0..2^24-1> [0, 0, 0]) = none := by decide +kernel
def cvErr (c : ClientComp Session) : Option (UInt8 × Option UInt16) := match c with | .abort f => failOf (.error f : Except Failure Unit) | _ => none
theorem cv_unoffered : cvErr (verifyServerSignature sess (.ed25519 (Vector.replicate 32 0)) (hs 15 [8, 7, 0, 0])) = some (40, none) := by decide +kernel
