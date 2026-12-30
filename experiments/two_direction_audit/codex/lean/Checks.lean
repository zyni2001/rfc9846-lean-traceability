module
import all tls.Connection.Driver
import all tls.Messages.HelloChecks
import all tls.Messages.Extensions
import all tls.Messages.Authentication
import all tls.Messages.ClientHello
import all tls.Messages.KeyExchange
import all tls.Records.Input
import all tls.Records.Output
import all tls.Records.Protection
import all tls.Records.Keys
import all tls.Wire
import all tls.Wire.Presentation
import all tls.Alerts
import all tls.Config
import all tls.Connection
import all tls.Client
import all Endian
import all tls.Connection.State
import all tls.Messages

open Spec.TlsConn Spec.TlsClient Spec.Tlsext Spec.Tlsext.Presentation Spec.Tlsrecord

def cfg : Config := {
  groups := [0x1d, 0x1d], keyShareGroups := [0x1d, 0x1d]
  signatureAlgorithms := [0x0403], anchors := [], host := [97]
  groups_supported := by simp [supportedGroups, NamedGroup.x25519]
  keyShareGroups_sublist := by simp
  signatureAlgorithms_supported := by simp [supportedSignatureAlgorithms, SignatureScheme.ecdsa_secp256r1_sha256]
  anchors_parse := by simp
  host_length := by decide
}

def offer := do
  let share : KeyShareEntry := ⟨0x1d, ← vectorOf? (List.replicate 32 (1 : UInt8))⟩
  let (ch, _) ← makeOffer cfg helloRetryRequestRandom (List.replicate 32 0) [share, share] none
  return ch


def alertOf {α} (e : Except AlertDescription α) : Option UInt8 :=
  match e with | .ok _ => none | .error a => some a

example : identifiesRetry 0x0304 helloRetryRequestRandom.toList = false := by decide +kernel
example : (checkHeader {} ⟨22, 0x0400, 50⟩).isOk = false := by decide +kernel
example : RecordLayer.dropsCCS {} = false := by decide +kernel
example : RecordLayer.dropsCCS {sentChangeCipherSpec := true} = true := by decide +kernel
example : (readExtensions [] .encrypted_extensions [255,171,0,0,255,171,0,0]).isOk = true := by decide +kernel
example : alertOf (readExtensions [] .certificate_request [0,0,0,0]) = some 47 := by decide +kernel
example : (readExtensions [] .encrypted_extensions [0,21,0,0]).isOk = true := by decide +kernel
example : (decodeWhole opaque<1..2^16-1><0..2^16-1> [0,0]).isOk = true := by decide +kernel
example : alertOf (splitMessage [24] [24,0,0,2,0,0]) = some 47 := by decide +kernel
example : (fragments []).length = 0 := by decide +kernel
#eval (innerSplit (List.replicate 16384 1 ++ [23,0])).map fun p => (p.content.length,p.length_of_padding)
example : alertOf (readCertificateEntries [] [1,1,0,0,0]) = some 50 := by decide +kernel
example : alertOf (readNewSessionTicket ⟨4, opaqueOf [0,0,0,0,0,0,0,0,0,0,0,0,0] (by decide)⟩) = some 50 := by decide +kernel
example : cfg.groups = [29,29] ∧ cfg.keyShareGroups = [29,29] := by decide +kernel

example : (offer.map fun ch => (offeredGroups ch, (offeredShares ch).map (·.group))) = some ([29,29],[29,29]) := by decide +kernel
def reply (legacy : UInt16) (versions : List Extension) :=
  offer.map fun ch => checkServerHello ch none true
    ⟨legacy, helloRetryRequestRandom, ch.legacy_session_id.items, CipherSuite.TLS_AES_128_GCM_SHA256, 0,
      versions ++ [⟨51, opaqueOf ([0,29,0,32] ++ List.replicate 32 1) (by decide)⟩]⟩
example : (reply 0x0304 []).map Except.isOk = some true := by decide +kernel
example : (reply 0x0304 [⟨43, opaqueOf [3,4] (by decide)⟩]).map Except.isOk = some true := by decide +kernel
example : (reply 0x0302 [⟨43, opaqueOf [3,4] (by decide)⟩]).map Except.isOk = some true := by decide +kernel
example : (readExtensions [] .encrypted_extensions [255,171,0,0]).toOption.map (encryptedExtensionsAreValid (offer.get (by decide +kernel))) = some true := by decide +kernel
example : (readExtensions [] .encrypted_extensions [0,21,0,0]).toOption.map (encryptedExtensionsAreValid (offer.get (by decide +kernel))) = some true := by decide +kernel
example : alertOf (splitMessage [20] [20,0,0,65]) = some 47 := by decide +kernel
example : (splitMessage [8] [8,0,78,33]).isOk = false := by decide +kernel
example : (splitMessage [11] [11,0,64,1]).isOk = false := by decide +kernel
example : (splitMessage [13] [13,0,64,1]).isOk = false := by decide +kernel
example : alertOf (splitMessage [13] [13,0,64,1]) = some 47 := by decide +kernel
example : (readExtensions [] .certificate_request [0,13,0,4,0,2,4,3]).isOk = true := by decide +kernel

def testRequest : Handshake :=
  ⟨13, opaqueOf [1,1,0,8,0,13,0,4,0,2,4,3] (by decide)⟩

def session : Session :=
  ⟨offer.get (by decide +kernel), Spec.Tls13.aes128GcmSha256, [], [], [], none⟩

example : (readCertificateRequest session testRequest).toOption.bind (·.certificateRequest) = some [1] := by decide +kernel
example : (emptyCertificate [1]) = some [11,0,0,5,1,1,0,0,0] := by decide +kernel
example : (readCertificateRequest session ⟨13,opaqueOf [0,0,14,0,13,0,4,0,2,4,3,0,47,0,2,0,0] (by decide)⟩).isOk = true := by decide +kernel
example : (readExtensions [] .certificate_request [0,13,0,4,0,2,4,3,0,0,0,0]).isOk = false := by decide +kernel
example : (readExtensions [] .encrypted_extensions [255,171,0,0,255,171,0,0]).toOption.map (encryptedExtensionsAreValid session.offer) = some true := by decide +kernel
example : (readExtensions [] .certificate [255,171,0,0]).isOk = true := by decide +kernel
example : (readExtensions [] .new_session_ticket [255,171,0,0,255,171,0,0]).isOk = true := by decide +kernel
example : (checkHeader {sentChangeCipherSpec := true} ⟨20,0x0303,1⟩).isOk = true := by decide +kernel
example : (openFragment {sentChangeCipherSpec := true} ⟨20,0x0303,1⟩ [1]).isOk = true := by decide +kernel
example : (openFragment {} ⟨20,0x0303,1⟩ [1]).toOption.map (fun p => match p.1 with | .content _ _ => true | _ => false) = some true := by decide +kernel
example : alertOf (readKeyUpdate ⟨24,opaqueOf [0,0] (by decide)⟩) = some 50 := by decide +kernel

example (c : Config) : c.keyShareGroups ≠ [] := c.keyShareGroups_sublist.1
example (c : Config) : 0x17 ∉ c.groups := by
  intro h
  have h' := c.groups_supported.2 h
  exact (by decide +kernel : 0x17 ∉ supportedGroups) h'

example : (fragments (List.replicate 40000 0)).map List.length = [16384,16384,7232] := by decide +kernel
example : (fragments [1,2]).length = 1 := by decide +kernel
example : (headerAlert [23] ⟨23,0x0301,0xffff⟩) = some 50 := by decide +kernel
example : (headerAlert [23] ⟨23,0x0303,0xffff⟩) = some 22 := by decide +kernel
example : (extensionAlert [] .encrypted_extensions [] 13) = some 47 := by decide +kernel
example : (extensionAlert [] .encrypted_extensions [] 16) = some 110 := by decide +kernel
example : (extensionAlert [] .encrypted_extensions [] 14) = some 47 := by decide +kernel
example : (extensionAlert [] .encrypted_extensions [] 21) = none := by decide +kernel
example : (extensionAlert [] .certificate_request [] 48) = none := by decide +kernel
example : (extensionAlert [] .certificate_request [] 0) = some 47 := by decide +kernel
example : (extensionAlert [] .certificate [] 0xffab) = none := by decide +kernel
example : (extensionAlert [] .certificate_request [0xffab] 0xffab) = none := by decide +kernel
example : (certificateAlert .signature) = 51 := by decide +kernel
example : (certificateAlert .notYetValid) = 42 := by decide +kernel
example : (certificateAlert .unspecified) = 80 := by decide +kernel
example : (certificateAlert .weak) = 42 := by decide +kernel
example : (alertOf (checkRetryFields session.offer none
    ⟨0x0303,helloRetryRequestRandom,session.offer.legacy_session_id.items,
      CipherSuite.TLS_AES_128_GCM_SHA256,0,[⟨51,opaqueOf [0,29] (by decide)⟩]⟩)) = some 47 := by decide +kernel
example : (alertOf (readHello ⟨session.offer,none,[]⟩
    ([3,3] ++ List.replicate 32 0 ++ [33] ++ List.replicate 33 0 ++ [19,1,0,0,0]))) = some 47 := by decide +kernel
example : (alertOf (readHello ⟨session.offer,none,[]⟩
    ([3,3] ++ List.replicate 32 0 ++ [0,19,1,0]))) = none := by decide +kernel
example : (readHello ⟨session.offer,none,[]⟩
    ([3,3] ++ List.replicate 32 0 ++ [0,19,1,0,0,0])).isOk = true := by decide +kernel
example : (alertOf (readHello ⟨session.offer,none,[]⟩
    ([3,3] ++ List.replicate 32 0 ++ [0,19,1,0,0,10,0,16,0,0,0,43,0,2,3,2]))) = some 110 := by decide +kernel
example : (alertOf (checkRetryFields session.offer none
    ⟨0x0303,helloRetryRequestRandom,session.offer.legacy_session_id.items,
      CipherSuite.TLS_AES_128_GCM_SHA256,0,[⟨43,opaqueOf [3,4] (by decide)⟩,⟨51,opaqueOf [10,10,0] (by decide)⟩]⟩)) = some 47 := by decide +kernel
example : (alertOf (readKeyUpdate ⟨24,opaqueOf [2] (by decide)⟩)) = some 47 := by decide +kernel
example : (sentExtensionTypes session.offer).contains 50 = false := by decide +kernel
example : (sentExtensionTypes session.offer).contains 47 = false := by decide +kernel
example : (sentExtensionTypes session.offer).contains 49 = false := by decide +kernel
example : (sentExtensionTypes session.offer).contains 41 = false := by decide +kernel
example : (sentExtensionTypes session.offer).contains 42 = false := by decide +kernel
example : (sentExtensionTypes session.offer).contains 0 = true := by decide +kernel
example : (sentExtensionTypes session.offer).contains 21 = false := by decide +kernel
example : (extensionData session.offer.extensionList 45) = some [1,1] := by decide +kernel
example : (extensionData session.offer.extensionList 43) = some [2,3,4] := by decide +kernel
example : (session.offer.cipher_suites.items).length = 3 := by decide +kernel
example : (session.offer.cipher_suites.items).contains CipherSuite.TLS_AES_128_CCM_SHA256 = false := by decide +kernel

example : (postHandshake.types).contains 13 = false := by decide +kernel
example : (readExtensions [] .encrypted_extensions [0,10,0,0]).isOk = false := by decide +kernel
example : (readExtensions [10] .encrypted_extensions [0,10,0,0]).toOption.map (encryptedExtensionsAreValid session.offer) = some true := by decide +kernel
example : (readExtensions [10] .encrypted_extensions [0,10,0,6,0,4,0,29,0,29]).toOption.map (encryptedExtensionsAreValid session.offer) = some true := by decide +kernel
example : (reply 0x0303 []).map Except.isOk = some false := by decide +kernel
example : (headerAlert [23,20] ⟨20,0x0301,1⟩) = some 50 := by decide +kernel
example : (headerAlert [23,20] ⟨20,0x0303,1⟩) = none := by decide +kernel
example : (alertOf (splitMessage [24] [24,0,0,1,0])) = none := by decide +kernel
example : (splitMessage [24] [24,0,0,0]).isOk = true := by decide +kernel
example : (readKeyUpdate ⟨24,opaqueOf [] (by decide)⟩).isOk = false := by decide +kernel

