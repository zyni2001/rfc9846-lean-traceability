module
import all tls.Connection.State
import all Partial
import all Endian
import all tls.Alerts
import all tls.Client
import all tls.Messages
import all tls.Messages.KeyExchange
import all tls.Messages.Extensions
import all tls.Messages.HelloChecks
import all tls.Wire
import all tls.Wire.Presentation
open Spec.TlsConn Spec.TlsClient Spec.Tlsext Spec.Tlsext.Presentation

def alertOf (r : Except AlertDescription α) : Option Nat :=
  match r with | .ok _ => none | .error a => some a.toNat
/-- lifetime, age_add, a one-byte nonce, the ticket, and the extension block. -/
def nst (ticket exts : List UInt8) : Option (Option Nat) := do
  let m ← Codec.decodeExact (α := Handshake)
    (let b := [0,0,0,1, 0,0,0,0, 1,0] ++ [0, UInt8.ofNat ticket.length] ++ ticket ++ [0, UInt8.ofNat exts.length] ++ exts
     [4, 0, 0, UInt8.ofNat b.length] ++ b)
  return alertOf (readNewSessionTicket m)
-- control: accepted
theorem ticket_control : nst [7] [] = some none := by decide +kernel
-- empty ticket
theorem ticket_empty_aborts : nst [] [] = some (some 50) := by decide +kernel
-- well-formed ticket with a misplaced key_share extension
theorem ticket_misplaced_extension_aborts : nst [7] [0,51,0,0] = some (some 47) := by decide +kernel
-- duplicate early_data
theorem ticket_duplicate_extension_aborts : nst [7] [0,42,0,4,0,0,0,1,0,42,0,4,0,0,0,1] = some (some 47) := by decide +kernel
/-- What readExtensions says for a ServerHello block when only supported_versions and key_share were sent. -/
def sh (block : List UInt8) := alertOf (readExtensions [43, 51] .server_hello block)
-- old version alone passes this stage
theorem old_version_passes_first_stage : sh [0,43,0,2,3,2] = none := by decide +kernel
-- old version plus unsolicited pre_shared_key: stops here
theorem unsolicited_extension_hides_old_version : sh [0,43,0,2,3,2, 0,41,0,2,0,0] = some 110 := by decide +kernel
-- the alert that section 4.3.1 requires
theorem old_version_alone : alertOf (versionsCheck [3,2]) = some 47 := by decide +kernel
/-- Marking any connection as failed leaves its record keys in the state. -/
theorem failure_keeps_keys (st : State) (alert : Option AlertDescription) (env : Env) :
    ∃ next, ((markFailed alert).run env).run st = pure ((), next) ∧ next.records = st.records :=
  ⟨_, rfl, rfl⟩
