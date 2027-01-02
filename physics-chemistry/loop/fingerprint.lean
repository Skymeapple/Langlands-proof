/-! Statement fingerprints. `fingerprint.py` prepends the imports and appends one `#fingerprints` line with all theorems.

The fingerprint of a theorem is a hash of its type together with every definition of this repository that the type
uses, directly or through other definitions: types and bodies of definitions, types and constructors of structures.
Proofs are not included. Binder names and comments do not matter. -/
open Lean Elab Command Meta

namespace Fingerprint

def isLocal (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => (env.header.moduleNames[i.toNat]!).getRoot ∈
      [`PhysChem, `Modularity32, `Challenge, `Verified, `Tests, `CrossCheck, `Audit]
  | none => true

def str (seed : UInt64) (s : String) : UInt64 := mixHash seed (hash s)

partial def levelHash (seed : UInt64) : Level → UInt64
  | .zero => mixHash seed 1
  | .succ l => mixHash 2 (levelHash seed l)
  | .max a b => mixHash 3 (mixHash (levelHash seed a) (levelHash seed b))
  | .imax a b => mixHash 4 (mixHash (levelHash seed a) (levelHash seed b))
  | .param n => mixHash 5 (str seed n.toString)
  | .mvar _ => 6

def binder : BinderInfo → UInt64
  | .default => 1 | .implicit => 2 | .strictImplicit => 3 | .instImplicit => 4

partial def exprHash (seed : UInt64) (e : Expr) : StateM (Std.HashMap Expr UInt64) UInt64 := do
  if let some h := (← get)[e]? then return h
  let h ← match e with
    | .bvar i => pure (mixHash 11 (mixHash seed (UInt64.ofNat i)))
    | .fvar _ | .mvar _ => pure 12
    | .sort l => pure (mixHash 13 (levelHash seed l))
    | .const n ls => pure (ls.foldl (fun h l => mixHash h (levelHash seed l)) (mixHash 14 (str seed n.toString)))
    | .app f a => return mixHash 15 (mixHash (← exprHash seed f) (← exprHash seed a))
    | .lam _ t b i => return mixHash 16 (mixHash (binder i) (mixHash (← exprHash seed t) (← exprHash seed b)))
    | .forallE _ t b i => return mixHash 17 (mixHash (binder i) (mixHash (← exprHash seed t) (← exprHash seed b)))
    | .letE _ t v b _ => return mixHash 18 (mixHash (← exprHash seed t) (mixHash (← exprHash seed v) (← exprHash seed b)))
    | .lit (.natVal n) => pure (mixHash 19 (str seed (toString n)))
    | .lit (.strVal s) => pure (mixHash 20 (str seed s))
    | .mdata _ e => exprHash seed e
    | .proj n i e => return mixHash 21 (mixHash (mixHash (str seed n.toString) (UInt64.ofNat i)) (← exprHash seed e))
  modify (·.insert e h)
  return h

/-- What counts of a declaration: theorems only through their type. -/
def parts (env : Environment) (n : Name) : Name × List Expr :=
  match env.find? n with
  | some (.defnInfo d) => (n, [d.type, d.value])
  | some (.opaqueInfo d) => (n, [d.type, d.value])
  | some (.inductInfo d) => (n, d.type :: d.ctors.filterMap fun c => (env.find? c).map (·.type))
  | some (.ctorInfo d) => (d.induct, [])
  | some (.recInfo d) => (d.getMajorInduct, [])
  | some c => (n, [c.type])
  | none => (n, [])

partial def closure (env : Environment) (todo : List Name) (seen : NameSet) : NameSet :=
  match todo with
  | [] => seen
  | n :: todo =>
    if seen.contains n || !isLocal env n then closure env todo seen else
    let (m, es) := parts env n
    let next := if m == n then es.flatMap fun e => e.getUsedConstants.toList else [m]
    closure env (next ++ todo) (if m == n then seen.insert n else seen)

/-- Hashes of expressions and of whole declarations, kept between theorems. -/
structure Cache where
  exprs : Std.HashMap Expr UInt64 := {}
  decls : Std.HashMap Name UInt64 := {}

def exprHash' (seed : UInt64) (e : Expr) : StateM Cache UInt64 := fun c =>
  let (h, m) := (exprHash seed e).run c.exprs
  (h, { c with exprs := m })

def declHash (env : Environment) (seed : UInt64) (n : Name) : StateM Cache UInt64 := do
  if let some h := (← get).decls[n]? then return h
  let mut h := str seed n.toString
  for e in (parts env n).2 do h := mixHash h (← exprHash' seed e)
  modify fun c => { c with decls := c.decls.insert n h }
  return h

def one (env : Environment) (seed : UInt64) (thm : Name) (type : Expr) (deps : List Name) : StateM Cache UInt64 := do
  let mut h := mixHash (str seed thm.toString) (← exprHash' seed type)
  for n in deps do h := mixHash h (← declHash env seed n)
  return h

def hex (u : UInt64) : String :=
  let s := String.ofList (Nat.toDigits 16 u.toNat)
  "".pushn '0' (16 - s.length) ++ s

elab "#fingerprints " ns:ident* : command => liftTermElabM do
  let env ← getEnv
  let mut c1 : Cache := {}
  let mut c2 : Cache := {}
  for n in ns do
    let some c := env.find? n.getId | throwError "unknown {n.getId}"
    let .thmInfo _ := c | throwError "not a theorem: {n.getId}"
    let deps := ((closure env c.type.getUsedConstants.toList {}).toList.map fun n => (n.toString, n)).mergeSort
      (fun a b => a.1 ≤ b.1) |>.map (·.2)
    let (h1, c1') := (one env 7919 n.getId c.type deps).run c1
    let (h2, c2') := (one env 104729 n.getId c.type deps).run c2
    c1 := c1'; c2 := c2'
    let user := deps.filter fun d => !d.isInternalDetail && !(env.find? d matches some (.thmInfo _))
    let s ← withOptions (fun o => pp.funBinderTypes.set o true) do PrettyPrinter.ppSignature n.getId
    IO.println (Json.compress (Json.mkObj [("name", toJson n.getId.toString), ("hash", toJson (hex h1 ++ hex h2)),
      ("statement", toJson (s.fmt.pretty 110)), ("definitions", toJson (user.map (·.toString)))]))

end Fingerprint
