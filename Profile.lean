import tls.Config

namespace RfcTrace
open Spec.TlsConn

/-- Read the extra premise from the upstream configuration type. -/
theorem initialSharesNonempty (cfg : Config) : cfg.keyShareGroups ≠ [] :=
  cfg.keyShareGroups_sublist.1

/-- The order condition by itself does not imply that premise. -/
theorem emptyRespectsOrder {α : Type} (groups : List α) :
    ([] : List α).Sublist groups := by
  induction groups with
  | nil => exact List.Sublist.slnil
  | cons a _ ih => exact List.Sublist.cons a ih

#print axioms initialSharesNonempty
#print axioms emptyRespectsOrder
end RfcTrace
