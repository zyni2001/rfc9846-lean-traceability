module
import all Signature
import all Algorithms.Signatures
import all Algorithms.Hashes
import all tls.CertificatePolicy
import all tls.Config
import all tls.Wire

open Spec.TlsClient

theorem sha224_not_weak : weakSignature ⟨[1, 2, 840, 113549, 1, 1, 14], none⟩ = false := by decide +kernel
theorem dsa_not_weak : weakSignature ⟨[2, 16, 840, 1, 101, 3, 4, 3, 2], none⟩ = false := by decide +kernel
theorem dsa_known : Spec.Keys.signatureAlgorithmKnown ⟨[2, 16, 840, 1, 101, 3, 4, 3, 2], none⟩ = true := by decide +kernel

def sigCfg : Spec.TlsConn.Config where
  groups := [0x1d]
  keyShareGroups := [0x1d]
  signatureAlgorithms := [0x0403, 0x0403]
  anchors := []
  host := [97]
  groups_supported := by decide
  keyShareGroups_sublist := by decide
  signatureAlgorithms_supported := by decide
  anchors_parse := by simp
  host_length := by decide
theorem dup_sigs : sigCfg.signatureAlgorithms.length = 2 := by decide +kernel
