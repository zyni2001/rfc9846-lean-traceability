module
public import Lean
public import tls.Connection
public import tls.ConnectionTheorems
public import tls.WireTheorems
public import tls.KeyScheduleTheorems
public import tls.Messages.ValidationTheorems
public import tls.Records.ProtectionTheorems
public import tls.Wire.PresentationTheorems
public import Spec
import all tls.ConnectionTheorems
import all tls.WireTheorems
import all tls.KeyScheduleTheorems
import all tls.Messages.ValidationTheorems
import all tls.Records.ProtectionTheorems
import all tls.Wire.PresentationTheorems
import all tls.Alerts
import all tls.Calls
import all tls.CertificatePolicy
import all tls.Client
import all tls.ClientComp
import all tls.Config
import all tls.Connection
import all tls.Connection.Driver
import all tls.Connection.State
import all tls.Events
import all tls.KeySchedule
import all tls.Messages
import all tls.Messages.Authentication
import all tls.Messages.ClientHello
import all tls.Messages.Extensions
import all tls.Messages.HelloChecks
import all tls.Messages.KeyExchange
import all tls.Messages.Session
import all tls.Messages.Validation
import all tls.Random
import all tls.Records.Input
import all tls.Records.Keys
import all tls.Records.Output
import all tls.Records.Protection
import all tls.Wire
import all tls.Wire.Presentation
import all Spec
public meta import Lean

/-!
Stage B. Export declaration facts from the elaborated environment of the pinned Axiom revision.
Each output line is one JSON object. Nothing here matches source text.
-/

open Lean Meta Elab Command

meta def tlsModule (env : Environment) (n : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? n
  let m := env.header.moduleNames[idx.toNat]!
  if (`tls).isPrefixOf m || m == `Spec then some m else none

/-- Natural-number and string literals in an expression. -/
meta def literals (e : Expr) : Array String := Id.run do
  let mut out := #[]
  let mut todo := [e]
  let mut seen : Std.HashSet Expr := {}
  while !todo.isEmpty do
    let x := todo.head!
    todo := todo.tail!
    if seen.contains x then continue
    seen := seen.insert x
    match x with
    | .lit (.natVal n) => out := out.push (toString n)
    | .lit (.strVal s) => out := out.push s
    | .app f a => todo := f :: a :: todo
    | .lam _ t b _ | .forallE _ t b _ => todo := t :: b :: todo
    | .letE _ t v b _ => todo := t :: v :: b :: todo
    | .mdata _ b | .proj _ _ b => todo := b :: todo
    | _ => pure ()
  return out

meta def kindOf : ConstantInfo → String
  | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque" | .inductInfo _ => "inductive" | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor" | .quotInfo _ => "quot"

meta def shown (n : Name) : String := toString (privateToUserName n)

set_option maxHeartbeats 0 in
run_cmd liftTermElabM do
  let env ← getEnv
  for (name, info) in env.constants.map₁.toList do
    let some mod := tlsModule env name | continue
    let user := privateToUserName name
    let range ← findDeclarationRanges? name
    let value := info.value? (allowOpaque := true)
    let deps := (info.type.getUsedConstants ++ (value.map (·.getUsedConstants)).getD #[]).filter
      fun d => (tlsModule env d).isSome
    -- Propositional binders of the declaration: explicit hypotheses.
    let hyps ← try forallTelescope info.type fun xs _ => do
        let mut out := #[]
        for x in xs do
          let t ← inferType x
          if ← isProp t then out := out.push (toString (← ppExpr t))
        return out
      catch _ => pure #[]
    let arity ← try forallTelescope info.type fun xs _ => return xs.size catch _ => pure 0
    -- Propositional structure fields: invariants every inhabitant must satisfy.
    let mut invariants : Array Json := #[]
    if isStructure env name then
      for field in getStructureFields env name do
        let some proj := getProjFnForField? env name field | continue
        let some pinfo := env.find? proj | continue
        let inv ← try forallTelescope pinfo.type fun _ t => do
            if ← isProp t then return some (toString (← ppExpr t)) else return none
          catch _ => pure none
        if let some t := inv then
          invariants := invariants.push (Json.mkObj [("field", toString field), ("prop", t)])
    let j := Json.mkObj [
      ("name", shown name), ("internal", Json.bool user.isInternalDetail),
      ("module", toString mod), ("kind", kindOf info),
      ("line", (range.map (·.range.pos.line)).getD 0), ("endLine", (range.map (·.range.endPos.line)).getD 0),
      ("arity", arity), ("type", toString (← ppExpr info.type)), ("hasValue", value.isSome),
      ("deps", toJson (deps.map shown)), ("hypotheses", toJson hyps),
      ("invariants", Json.arr invariants),
      ("literals", toJson ((value.map literals).getD #[]))]
    IO.println ("@@" ++ j.compress)

/-! Axiom dependencies of the specification itself. -/
#print axioms Spec.TlsConn.spec
