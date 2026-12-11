import Mathlib

/-!
# Multipole expansion: the dipole potential is harmonic

The electric dipole potential `φ = z/r³` (the `l = 1` term of the multipole expansion,
the field of two opposite charges in the limit of zero separation) satisfies Laplace's
equation `Δφ = 0` away from the origin, with second partials as iterated `deriv`s. The
monopole term `1/r` is `Coulomb.coulomb_harmonic`.
-/

open Real Filter Topology

noncomputable section

namespace FormalPhys.Multipole

variable (c : ℝ)

theorem e1 (x : ℝ) (h : 0 < x ^ 2 + c) :
    HasDerivAt (fun x => 1 / √(x ^ 2 + c) ^ 3) (-3 * x / √(x ^ 2 + c) ^ 5) x := by
  have hs : √(x ^ 2 + c) ≠ 0 := (Real.sqrt_pos.mpr h).ne'
  have hr2 : √(x ^ 2 + c) ^ 2 = x ^ 2 + c := Real.sq_sqrt h.le
  have := ((((hasDerivAt_pow 2 x).add_const c).sqrt h.ne').pow 3).inv (pow_ne_zero 3 hs)
  simp only [one_div]
  convert this using 1
  field_simp
  linear_combination (6 * x * √(x ^ 2 + c) ^ 5) * hr2

theorem e2 (x : ℝ) (h : 0 < x ^ 2 + c) :
    HasDerivAt (fun x => -3 * x / √(x ^ 2 + c) ^ 5)
      (-3 / √(x ^ 2 + c) ^ 5 + 15 * x ^ 2 / √(x ^ 2 + c) ^ 7) x := by
  have hs : √(x ^ 2 + c) ≠ 0 := (Real.sqrt_pos.mpr h).ne'
  have hr2 : √(x ^ 2 + c) ^ 2 = x ^ 2 + c := Real.sq_sqrt h.le
  have := ((hasDerivAt_id x).const_mul (-3)).div
    ((((hasDerivAt_pow 2 x).add_const c).sqrt h.ne').pow 5) (pow_ne_zero 5 hs)
  convert this using 1
  field_simp
  linear_combination (0 : ℝ) * hr2

/-- Along the dipole axis: `h(z) = z/√(z²+c)³`. -/
theorem f1 (z : ℝ) (h : 0 < z ^ 2 + c) :
    HasDerivAt (fun z => z / √(z ^ 2 + c) ^ 3)
      (1 / √(z ^ 2 + c) ^ 3 - 3 * z ^ 2 / √(z ^ 2 + c) ^ 5) z := by
  have hs : √(z ^ 2 + c) ≠ 0 := (Real.sqrt_pos.mpr h).ne'
  have hr2 : √(z ^ 2 + c) ^ 2 = z ^ 2 + c := Real.sq_sqrt h.le
  have := (hasDerivAt_id z).div ((((hasDerivAt_pow 2 z).add_const c).sqrt h.ne').pow 3)
    (pow_ne_zero 3 hs)
  convert this using 1
  field_simp
  linear_combination (-6 * z ^ 2 * √(z ^ 2 + c) ^ 8) * hr2

theorem f2 (z : ℝ) (h : 0 < z ^ 2 + c) :
    HasDerivAt (fun z => 1 / √(z ^ 2 + c) ^ 3 - 3 * z ^ 2 / √(z ^ 2 + c) ^ 5)
      (-9 * z / √(z ^ 2 + c) ^ 5 + 15 * z ^ 3 / √(z ^ 2 + c) ^ 7) z := by
  have hs : √(z ^ 2 + c) ≠ 0 := (Real.sqrt_pos.mpr h).ne'
  have hr2 : √(z ^ 2 + c) ^ 2 = z ^ 2 + c := Real.sq_sqrt h.le
  have := (e1 c z h).sub (((hasDerivAt_pow 2 z).const_mul 3).div
    ((((hasDerivAt_pow 2 z).add_const c).sqrt h.ne').pow 5) (pow_ne_zero 5 hs))
  convert this using 1
  field_simp
  linear_combination (0 : ℝ) * hr2

theorem ev (x : ℝ) (h : 0 < x ^ 2 + c) : ∀ᶠ x' in 𝓝 x, 0 < x' ^ 2 + c :=
  continuousAt_const.eventually_lt ((continuous_pow 2).add continuous_const).continuousAt h

/-- Transverse second partial of `z/r³` (with `c` the other squared coordinates). -/
theorem transverse_second (z x : ℝ) (h : 0 < x ^ 2 + c) :
    deriv (deriv (fun x => z * (1 / √(x ^ 2 + c) ^ 3))) x =
      z * (-3 / √(x ^ 2 + c) ^ 5 + 15 * x ^ 2 / √(x ^ 2 + c) ^ 7) := by
  have heq : deriv (fun x => z * (1 / √(x ^ 2 + c) ^ 3)) =ᶠ[𝓝 x]
      fun x => z * (-3 * x / √(x ^ 2 + c) ^ 5) := by
    filter_upwards [ev c x h] with x' hx' using ((e1 c x' hx').const_mul z).deriv
  rw [heq.deriv_eq, ((e2 c x h).const_mul z).deriv]

/-- Axial second partial of `z/r³`. -/
theorem axial_second (z : ℝ) (h : 0 < z ^ 2 + c) :
    deriv (deriv (fun z => z / √(z ^ 2 + c) ^ 3)) z =
      -9 * z / √(z ^ 2 + c) ^ 5 + 15 * z ^ 3 / √(z ^ 2 + c) ^ 7 := by
  have heq : deriv (fun z => z / √(z ^ 2 + c) ^ 3) =ᶠ[𝓝 z]
      fun z => 1 / √(z ^ 2 + c) ^ 3 - 3 * z ^ 2 / √(z ^ 2 + c) ^ 5 := by
    filter_upwards [ev c z h] with z' hz' using (f1 c z' hz').deriv
  rw [heq.deriv_eq, (f2 c z h).deriv]

/-- The dipole potential. -/
def φ (x y z : ℝ) : ℝ := z / √(x ^ 2 + y ^ 2 + z ^ 2) ^ 3

/-- **The dipole potential is harmonic**: `Δ(z/r³) = 0` away from the origin. -/
theorem dipole_harmonic (x y z : ℝ) (h : 0 < x ^ 2 + y ^ 2 + z ^ 2) :
    deriv (deriv (fun x' => φ x' y z)) x + deriv (deriv (fun y' => φ x y' z)) y +
      deriv (deriv (fun z' => φ x y z')) z = 0 := by
  set S := x ^ 2 + y ^ 2 + z ^ 2 with hSdef
  have ex : (fun x' => φ x' y z) = fun x' => z * (1 / √(x' ^ 2 + (y ^ 2 + z ^ 2)) ^ 3) := by
    funext x'; simp only [φ]; ring_nf
  have ey : (fun y' => φ x y' z) = fun y' => z * (1 / √(y' ^ 2 + (x ^ 2 + z ^ 2)) ^ 3) := by
    funext y'; simp only [φ]; ring_nf
  have ez : (fun z' => φ x y z') = fun z' => z' / √(z' ^ 2 + (x ^ 2 + y ^ 2)) ^ 3 := by
    funext z'; simp only [φ]; ring_nf
  have sx : x ^ 2 + (y ^ 2 + z ^ 2) = S := by rw [hSdef]; ring
  have sy : y ^ 2 + (x ^ 2 + z ^ 2) = S := by rw [hSdef]; ring
  have sz : z ^ 2 + (x ^ 2 + y ^ 2) = S := by rw [hSdef]; ring
  rw [ex, ey, ez, transverse_second _ _ _ (by rw [sx]; exact h),
    transverse_second _ _ _ (by rw [sy]; exact h), axial_second _ _ (by rw [sz]; exact h), sx, sy, sz]
  have hr2 : √S ^ 2 = S := Real.sq_sqrt h.le
  field_simp
  linear_combination (-15 * z * √S ^ 5) * hr2 + (-15 * z * √S ^ 5) * hSdef

end FormalPhys.Multipole
