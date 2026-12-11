import FormalPhys.BesselModes
import FormalPhys.ModeNormalization

/-!
# The second inflationary mode and canonical quantization for general `ν`

`BesselModes.lean` builds the regular Frobenius mode `v_ν(τ) = τ^{ν+1/2} u_ν(k²τ²)` for
every admissible index. The mode equation depends only on `ν²`, so `v_{−ν}` is a second
solution whenever `−ν` is admissible, i.e. whenever `ν` is not a positive integer
(`adm_neg_iff`); in particular on the slow-roll window `ν ∈ [5/4, 7/4]` around the
scale-invariant `ν = 3/2` (`adm_neg`).

* `u_zero`: `u_ν(0) = 1`;
* `second_mode`: `v_{−ν}` solves `v'' + (k² − (ν² − 1/4)/τ²) v = 0`;
* `wronskian_formula`: `W = v_ν v_{−ν}' − v_ν' v_{−ν} = −2ν U V + 2k²τ²(U V₁ − U₁ V)`;
* `wronskian_hasDerivAt_zero`, `wronskian_const`: Abel's identity on `τ > 0`;
* `wronskian_value`: **`W(v_ν, v_{−ν}) = −2ν` for every `τ > 0`**, the limit at `τ → 0⁺` of the
  explicit formula. For `ν ≠ 0` the two modes are linearly independent, so they span the
  whole solution space;
* `canonical_mode`, `canonical_mode_general`: for every non-integer `ν > 0`, `(v_{−ν} − i v_ν)/√(4ν)` satisfies the canonical
  normalization `v v̄' − v̄ v' = i`. With `ModeNormalization.bogoliubov_normalized` every
  normalized mode, and in particular the Bunch–Davies one, is a Bogoliubov transform of it;
  singling out Bunch–Davies needs the `kτ → −∞` asymptotics of these series.
-/

noncomputable section

open Real Filter Topology Set

namespace FormalPhys.BesselSecond

open FormalPhys.BesselModes

/-- `−ν` is admissible exactly when `ν` is not a positive integer. -/
theorem adm_neg_iff {ν : ℝ} : Adm (-ν) ↔ ∀ n : ℕ, ν ≠ n + 1 := by
  constructor
  · intro h n hn; exact h n (by rw [hn]; ring)
  · intro h j hj; exact h j (by linarith)

theorem adm_neg {ν : ℝ} (h1 : 5 / 4 ≤ ν) (h2 : ν ≤ 7 / 4) : Adm (-ν) := by
  rw [adm_neg_iff]; intro n hn
  rcases n with _ | _ | n
  · push_cast at hn; linarith
  · push_cast at hn; linarith
  · push_cast at hn; have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith

theorem adm_pos {ν : ℝ} (h1 : 5 / 4 ≤ ν) : Adm ν := adm_of_nonneg (by linarith)

theorem u_zero (ν : ℝ) : u ν 0 = 1 := by
  rw [u, tsum_eq_single 0]
  · simp [f0, c]
  · intro j hj; simp [f0, hj]

theorem second_mode {ν : ℝ} (hν : Adm (-ν)) (k τ : ℝ) (hτ : 0 < τ) :
    ∃ v' v'' : ℝ, HasDerivAt (v (-ν) k) v' τ ∧
      (∀ᶠ s in 𝓝 τ, HasDerivAt (v (-ν) k) (deriv (v (-ν) k) s) s) ∧
      HasDerivAt (deriv (v (-ν) k)) v'' τ ∧
      v'' + (k ^ 2 - (ν ^ 2 - 1 / 4) / τ ^ 2) * v (-ν) k τ = 0 := by
  have := mode_equation hν k τ hτ
  rwa [neg_sq] at this

/-- The Wronskian of the two modes. -/
def W (ν k τ : ℝ) : ℝ :=
  v ν k τ * deriv (v (-ν) k) τ - deriv (v ν k) τ * v (-ν) k τ

/-- Its explicit form, which extends continuously to `τ = 0`. -/
def E (ν k τ : ℝ) : ℝ :=
  -2 * ν * u ν (k ^ 2 * τ ^ 2) * u (-ν) (k ^ 2 * τ ^ 2)
    + 2 * k ^ 2 * τ ^ 2 * (u ν (k ^ 2 * τ ^ 2) * u₁ (-ν) (k ^ 2 * τ ^ 2)
      - u₁ ν (k ^ 2 * τ ^ 2) * u (-ν) (k ^ 2 * τ ^ 2))

theorem wronskian_formula {ν : ℝ} (hν : Adm ν) (hν' : Adm (-ν)) (k : ℝ) {τ : ℝ}
    (hτ : 0 < τ) : W ν k τ = E ν k τ := by
  rw [W, (hasDerivAt_v hν k τ hτ).deriv, (hasDerivAt_v hν' k τ hτ).deriv]
  have e1 : τ ^ (ν + 1 / 2) * τ ^ (-ν + 1 / 2 - 1) = 1 := by
    rw [← rpow_add hτ, show ν + 1 / 2 + (-ν + 1 / 2 - 1) = 0 by ring, rpow_zero]
  have e2 : τ ^ (ν + 1 / 2) * τ ^ (-ν + 1 / 2 + 1) = τ ^ 2 := by
    rw [← rpow_add hτ, show ν + 1 / 2 + (-ν + 1 / 2 + 1) = ((2 : ℕ) : ℝ) by push_cast; ring,
      rpow_natCast]
  have e3 : τ ^ (ν + 1 / 2 - 1) * τ ^ (-ν + 1 / 2) = 1 := by
    rw [← rpow_add hτ, show ν + 1 / 2 - 1 + (-ν + 1 / 2) = 0 by ring, rpow_zero]
  have e4 : τ ^ (ν + 1 / 2 + 1) * τ ^ (-ν + 1 / 2) = τ ^ 2 := by
    rw [← rpow_add hτ, show ν + 1 / 2 + 1 + (-ν + 1 / 2) = ((2 : ℕ) : ℝ) by push_cast; ring,
      rpow_natCast]
  simp only [v, E]
  set U := u ν (k ^ 2 * τ ^ 2)
  set V := u (-ν) (k ^ 2 * τ ^ 2)
  set U₁ := u₁ ν (k ^ 2 * τ ^ 2)
  set V₁ := u₁ (-ν) (k ^ 2 * τ ^ 2)
  linear_combination ((-ν + 1 / 2) * U * V) * e1 + (2 * k ^ 2 * U * V₁) * e2
    - ((ν + 1 / 2) * U * V) * e3 - (2 * k ^ 2 * U₁ * V) * e4

theorem wronskian_hasDerivAt_zero {ν : ℝ} (hν : Adm ν) (hν' : Adm (-ν)) (k : ℝ) {τ : ℝ}
    (hτ : 0 < τ) : HasDerivAt (W ν k) 0 τ := by
  obtain ⟨a', a'', ha, -, ha2, heq1⟩ := mode_equation hν k τ hτ
  obtain ⟨b', b'', hb, -, hb2, heq2⟩ := second_mode hν' k τ hτ
  have h := (ha.mul hb2).sub (ha2.mul hb)
  rw [ha.deriv, hb.deriv] at h
  convert h using 1
  linear_combination (-(v ν k τ)) * heq2 + v (-ν) k τ * heq1

theorem wronskian_const {ν : ℝ} (hν : Adm ν) (hν' : Adm (-ν)) (k : ℝ) {s t : ℝ}
    (hs : 0 < s) (hst : s < t) : W ν k t = W ν k s := by
  obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope (W ν k) (fun _ => (0 : ℝ)) hst
    (fun x hx => (wronskian_hasDerivAt_zero hν hν' k (hs.trans_le hx.1)).continuousAt
      |>.continuousWithinAt)
    (fun x hx => wronskian_hasDerivAt_zero hν hν' k (hs.trans hx.1))
  have : (W ν k t - W ν k s) / (t - s) = 0 := hc.symm
  rw [div_eq_zero_iff] at this
  rcases this with h | h
  · linarith
  · linarith

/-- **`W(v_ν, v_{−ν}) = −2ν` for every `τ > 0`.** -/
theorem wronskian_value {ν : ℝ} (hν : Adm ν) (hν' : Adm (-ν)) (k : ℝ) {τ : ℝ}
    (hτ : 0 < τ) : W ν k τ = -2 * ν := by
  have cu : ∀ μ, Adm μ → Continuous (u μ) := fun μ h =>
    continuous_iff_continuousAt.2 fun z => (hasDerivAt_u h z).continuousAt
  have cu₁ : ∀ μ, Adm μ → Continuous (u₁ μ) := fun μ h =>
    continuous_iff_continuousAt.2 fun z => (hasDerivAt_u₁ h z).continuousAt
  have hin : Continuous fun τ : ℝ => k ^ 2 * τ ^ 2 := by fun_prop
  have hEc : Continuous (E ν k) := by
    unfold E
    have := cu ν hν; have := cu (-ν) hν'; have := cu₁ ν hν; have := cu₁ (-ν) hν'
    exact (((continuous_const.mul ((cu ν hν).comp hin)).mul ((cu (-ν) hν').comp hin)).add
      ((continuous_const.mul (continuous_pow 2)).mul
        ((((cu ν hν).comp hin).mul ((cu₁ (-ν) hν').comp hin)).sub
          (((cu₁ ν hν).comp hin).mul ((cu (-ν) hν').comp hin)))))
  have hE0 : E ν k 0 = -2 * ν := by simp [E, u_zero]
  -- `E = W τ` on `(0, ∞)`
  have hconst : ∀ s, 0 < s → E ν k s = W ν k τ := by
    intro s hs
    rw [← wronskian_formula hν hν' k hs]
    rcases lt_trichotomy s τ with h | rfl | h
    · exact (wronskian_const hν hν' k hs h).symm
    · rfl
    · exact wronskian_const hν hν' k hτ h
  have h1 : Tendsto (E ν k) (𝓝[>] 0) (𝓝 (E ν k 0)) :=
    (hEc.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (E ν k) (𝓝[>] 0) (𝓝 (W ν k τ)) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun s hs => (hconst s hs).symm)
  rw [← hE0]; exact (tendsto_nhds_unique h1 h2).symm

/-- **The canonically normalized mode for general `ν > 0`.** -/
theorem canonical_mode {ν : ℝ} (hpos : 0 < ν) (hν : Adm ν) (hν' : Adm (-ν)) (k : ℝ) {τ : ℝ}
    (hτ : 0 < τ) :
    let a : ℝ := 1 / Real.sqrt (2 * (2 * ν))
    ModeNormalization.form (a * (v (-ν) k τ - Complex.I * v ν k τ))
      (a * (deriv (v (-ν) k) τ - Complex.I * deriv (v ν k) τ)) = Complex.I := by
  have hW := wronskian_value hν hν' k hτ
  have h : v (-ν) k τ * deriv (v ν k) τ - deriv (v (-ν) k) τ * v ν k τ = 2 * ν := by
    unfold W at hW; linarith
  have := ModeNormalization.normalized_mode (v (-ν) k τ) (deriv (v (-ν) k) τ) (v ν k τ)
    (deriv (v ν k) τ) (by rw [h]; linarith)
  rw [h] at this
  exact this

/-- **Canonical quantization for every non-integer `ν > 0`.** -/
theorem canonical_mode_general {ν : ℝ} (hpos : 0 < ν) (hni : ∀ n : ℕ, ν ≠ n + 1) (k : ℝ)
    {τ : ℝ} (hτ : 0 < τ) :
    let a : ℝ := 1 / Real.sqrt (2 * (2 * ν))
    ModeNormalization.form (a * (v (-ν) k τ - Complex.I * v ν k τ))
      (a * (deriv (v (-ν) k) τ - Complex.I * deriv (v ν k) τ)) = Complex.I :=
  canonical_mode hpos (adm_of_nonneg hpos.le) (adm_neg_iff.2 hni) k hτ

/-- The slow-roll window: `ν ∈ [5/4, 7/4]` (around scale invariance `ν = 3/2`). -/
theorem slow_roll_canonical {ν : ℝ} (h1 : 5 / 4 ≤ ν) (h2 : ν ≤ 7 / 4) (k : ℝ) {τ : ℝ}
    (hτ : 0 < τ) :
    let a : ℝ := 1 / Real.sqrt (2 * (2 * ν))
    ModeNormalization.form (a * (v (-ν) k τ - Complex.I * v ν k τ))
      (a * (deriv (v (-ν) k) τ - Complex.I * deriv (v ν k) τ)) = Complex.I :=
  canonical_mode (by linarith) (adm_pos h1) (adm_neg h1 h2) k hτ

end FormalPhys.BesselSecond
