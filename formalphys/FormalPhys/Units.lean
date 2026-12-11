/-
Physical quantities whose dimensions are checked by Lean's type system.

FormalGen checks units outside Lean: Python decides which unit equalities to state, and
Lean only does the exponent arithmetic, so a numeric literal added to a length passes
(`L + 1`). Here a quantity carries its SI dimension in its type. Adding a length to a
time, or a bare number to a length, does not typecheck.
-/
import Mathlib

noncomputable section

namespace FormalPhys

/-- SI dimension as exponents of (length, mass, time, current, temperature, amount,
luminous intensity). -/
@[ext] structure Dim where
  L : ℤ
  M : ℤ
  T : ℤ
  I : ℤ
  Θ : ℤ
  N : ℤ
  J : ℤ
  deriving DecidableEq, Repr

namespace Dim

instance : Zero Dim := ⟨⟨0, 0, 0, 0, 0, 0, 0⟩⟩
instance : Add Dim := ⟨fun a b => ⟨a.L + b.L, a.M + b.M, a.T + b.T, a.I + b.I, a.Θ + b.Θ, a.N + b.N, a.J + b.J⟩⟩
instance : Neg Dim := ⟨fun a => ⟨-a.L, -a.M, -a.T, -a.I, -a.Θ, -a.N, -a.J⟩⟩
instance : Sub Dim := ⟨fun a b => a + -b⟩

@[simp] theorem add_L (a b : Dim) : (a + b).L = a.L + b.L := rfl
@[simp] theorem add_M (a b : Dim) : (a + b).M = a.M + b.M := rfl
@[simp] theorem add_T (a b : Dim) : (a + b).T = a.T + b.T := rfl
@[simp] theorem add_I (a b : Dim) : (a + b).I = a.I + b.I := rfl
@[simp] theorem add_Θ (a b : Dim) : (a + b).Θ = a.Θ + b.Θ := rfl
@[simp] theorem add_N (a b : Dim) : (a + b).N = a.N + b.N := rfl
@[simp] theorem add_J (a b : Dim) : (a + b).J = a.J + b.J := rfl
@[simp] theorem zero_L : (0 : Dim).L = 0 := rfl
@[simp] theorem zero_M : (0 : Dim).M = 0 := rfl
@[simp] theorem zero_T : (0 : Dim).T = 0 := rfl
@[simp] theorem zero_I : (0 : Dim).I = 0 := rfl
@[simp] theorem zero_Θ : (0 : Dim).Θ = 0 := rfl
@[simp] theorem zero_N : (0 : Dim).N = 0 := rfl
@[simp] theorem zero_J : (0 : Dim).J = 0 := rfl
@[simp] theorem neg_L (a : Dim) : (-a).L = -a.L := rfl
@[simp] theorem neg_M (a : Dim) : (-a).M = -a.M := rfl
@[simp] theorem neg_T (a : Dim) : (-a).T = -a.T := rfl
@[simp] theorem neg_I (a : Dim) : (-a).I = -a.I := rfl
@[simp] theorem neg_Θ (a : Dim) : (-a).Θ = -a.Θ := rfl
@[simp] theorem neg_N (a : Dim) : (-a).N = -a.N := rfl
@[simp] theorem neg_J (a : Dim) : (-a).J = -a.J := rfl

/-- Dimensions form an abelian group, so dimensional bookkeeping is just group algebra. -/
instance : AddCommGroup Dim where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  neg_add_cancel a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec

def one : Dim := 0
def length : Dim := ⟨1, 0, 0, 0, 0, 0, 0⟩
def mass : Dim := ⟨0, 1, 0, 0, 0, 0, 0⟩
def time : Dim := ⟨0, 0, 1, 0, 0, 0, 0⟩
def current : Dim := ⟨0, 0, 0, 1, 0, 0, 0⟩
def temperature : Dim := ⟨0, 0, 0, 0, 1, 0, 0⟩
def velocity : Dim := ⟨1, 0, -1, 0, 0, 0, 0⟩
def acceleration : Dim := ⟨1, 0, -2, 0, 0, 0, 0⟩
def force : Dim := ⟨1, 1, -2, 0, 0, 0, 0⟩
def energy : Dim := ⟨2, 1, -2, 0, 0, 0, 0⟩
def pressure : Dim := ⟨-1, 1, -2, 0, 0, 0, 0⟩
def charge : Dim := ⟨0, 0, 1, 1, 0, 0, 0⟩
def voltage : Dim := ⟨2, 1, -3, -1, 0, 0, 0⟩

end Dim

/-- A real quantity of dimension `d`. -/
@[ext] structure Q (d : Dim) where
  val : ℝ

namespace Q

variable {d d₁ d₂ : Dim}

instance : Add (Q d) := ⟨fun a b => ⟨a.val + b.val⟩⟩
instance : Sub (Q d) := ⟨fun a b => ⟨a.val - b.val⟩⟩
instance : Neg (Q d) := ⟨fun a => ⟨-a.val⟩⟩
instance : Zero (Q d) := ⟨⟨0⟩⟩
instance : SMul ℝ (Q d) := ⟨fun c a => ⟨c * a.val⟩⟩
instance : HMul (Q d₁) (Q d₂) (Q (d₁ + d₂)) := ⟨fun a b => ⟨a.val * b.val⟩⟩
instance : HDiv (Q d₁) (Q d₂) (Q (d₁ - d₂)) := ⟨fun a b => ⟨a.val / b.val⟩⟩

@[simp] theorem add_val (a b : Q d) : (a + b).val = a.val + b.val := rfl
@[simp] theorem sub_val (a b : Q d) : (a - b).val = a.val - b.val := rfl
@[simp] theorem smul_val (c : ℝ) (a : Q d) : (c • a).val = c * a.val := rfl
@[simp] theorem mul_val (a : Q d₁) (b : Q d₂) : (a * b).val = a.val * b.val := rfl
@[simp] theorem div_val (a : Q d₁) (b : Q d₂) : (a / b).val = a.val / b.val := rfl

/-- Reinterpret a quantity at a provably equal dimension. -/
def cast (h : d₁ = d₂) (a : Q d₁) : Q d₂ := ⟨a.val⟩

@[simp] theorem cast_val (h : d₁ = d₂) (a : Q d₁) : (a.cast h).val = a.val := rfl

/-- Quantities of one dimension form a real vector space. -/
instance : AddCommGroup (Q d) where
  add_assoc a b c := by ext; simp [add_assoc]
  zero_add a := by ext; show 0 + a.val = a.val; simp
  add_zero a := by ext; show a.val + 0 = a.val; simp
  add_comm a b := by ext; simp [add_comm]
  neg_add_cancel a := by ext; show -a.val + a.val = 0; simp
  sub_eq_add_neg a b := by ext; show a.val - b.val = a.val + -b.val; ring
  nsmul := nsmulRec
  zsmul := zsmulRec

end Q

/-! ## Dimensional consistency of the basic laws -/

open Dim

/-- Newton's second law is dimensionally consistent: mass × acceleration is a force. -/
theorem newton_dims : mass + acceleration = force := by decide
/-- Kinetic energy m v² has the dimension of energy. -/
theorem kinetic_dims : mass + velocity + velocity = energy := by decide
/-- Work F x is an energy. -/
theorem work_dims : force + length = energy := by decide
/-- p V is an energy. -/
theorem pV_dims : pressure + (length + length + length) = energy := by decide
/-- q V is an energy. -/
theorem qV_dims : charge + voltage = energy := by decide

/-- F = m a, with the dimension check done by the type checker. -/
def newton (m : Q mass) (a : Q acceleration) : Q force := (m * a).cast newton_dims

/-- Kinetic energy ½ m v². -/
noncomputable def kinetic (m : Q mass) (v : Q velocity) : Q energy :=
  ((1 / 2 : ℝ) • (m * v * v)).cast kinetic_dims

/- The checks FormalGen's Python-side unit test lets through are type errors here: -/
#check_failure (fun (x : Q length) (t : Q time) => x + t)
#check_failure (fun (x : Q length) => x + (1 : ℝ))

end FormalPhys

end
