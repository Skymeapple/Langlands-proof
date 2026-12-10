/-
The numbers the FormalGen paper reports for the sunflower–bamboo design, proved from
the laminate law (`Laminate.lean`) and the section integral (`Profile.lean`) at the
design point of `examples/sunflower_bamboo/point.json`.

Paper claims covered (arXiv:2611.41809 v1):
* abstract and p. 8: rigidity rises from 6,049 to 14,882 N m², a factor of 2.46;
* p. 9 and Supp. Table 2: CalculiX gives 6,090 and 14,903 N m², within 0.7% and 0.2%,
  ratio 2.447 against 2.460;
* Supp. Methods: wall modulus 10.75 GPa at 0°; cantilever stiffness S_g = 35.44 and
  87.20 N/mm for ℓ = 800 mm, c₂ = 3.
-/
import PaperProofs.Laminate
import PaperProofs.Profile

open Real intervalIntegral

noncomputable section

namespace PaperProofs

/-- Flexural rigidity of the graded wall: B_g = π ∫ E r³ dr (state D: fibers at 53°). -/
def BD : ℝ := π * ∫ r in ri..ro, Emod Em (EoD - Em) ri rw ro r * r ^ 3
/-- State A: fibers aligned at 0°. -/
def BA : ℝ := π * ∫ r in ri..ro, Emod Em (EoA - Em) ri rw ro r * r ^ 3

theorem radii : ri < rw ∧ rw < ro := by simp only [ri, rw, ro]; norm_num

theorem J3D_value : ∫ r in ri..ro, Emod Em (EoD - Em) ri rw ro r * r ^ 3 = 22689695 / 11784 := by
  rw [J3_closed_form _ _ radii.1 radii.2, Eo_values.1]
  simp only [Em, ri, rw, ro]; norm_num

theorem J3A_value : ∫ r in ri..ro, Emod Em (EoA - Em) ri rw ro r * r ^ 3 = 113693 / 24 := by
  rw [J3_closed_form _ _ radii.1 radii.2, Eo_values.2]
  simp only [Em, ri, rw, ro]; norm_num

/-- "6,049 N m²" (exact value 6049.0308...). -/
theorem BD_bounds : 6049.02 < BD ∧ BD < 6049.04 := by
  rw [BD, J3D_value]
  have h1 := pi_gt_d6
  have h2 := pi_lt_d6
  norm_num at h1 h2 ⊢
  constructor <;> nlinarith

/-- "14,882 N m²" (exact value 14882.3789...). -/
theorem BA_bounds : 14882.37 < BA ∧ BA < 14882.39 := by
  rw [BA, J3A_value]
  have h1 := pi_gt_d6
  have h2 := pi_lt_d6
  norm_num at h1 h2 ⊢
  constructor <;> nlinarith

/-- The headline result: aligning the fibers multiplies the rigidity by exactly
55823263 / 22689695 = 2.4602914..., the paper's "2.46-fold". -/
theorem rigidity_ratio : BA / BD = 55823263 / 22689695 := by
  rw [BA, BD, J3A_value, J3D_value]
  field_simp
  ring

theorem rigidity_ratio_bounds : 2.460291 < BA / BD ∧ BA / BD < 2.460292 := by
  rw [rigidity_ratio]; norm_num

/-- Cantilever tip stiffness S_g = c₂ B_g / ℓ³ with ℓ = 0.8 m, c₂ = 3:
"35.44 and 87.20 N/mm". -/
theorem cantilever_stiffness :
    35440 < 3 * BD / 0.8 ^ 3 ∧ 3 * BD / 0.8 ^ 3 < 35450 ∧
    87200 < 3 * BA / 0.8 ^ 3 ∧ 3 * BA / 0.8 ^ 3 < 87210 := by
  obtain ⟨d1, d2⟩ := BD_bounds
  obtain ⟨a1, a2⟩ := BA_bounds
  have e : ∀ x : ℝ, 3 * x / 0.8 ^ 3 = x * (375 / 64) := fun x => by norm_num; ring
  simp only [e]
  norm_num at d1 d2 a1 a2 ⊢
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- The fine-mesh CalculiX results shipped in `examples/sunflower_bamboo/solver/`
(6090.248 and 14903.384 N m²) exceed the model by 0.68% and 0.14%, and their ratio
2.4470898... is 0.54% below the model's 2.4602914... -/
theorem simulation_agreement :
    0.0068 < 6090.248 / BD - 1 ∧ 6090.248 / BD - 1 < 0.0069 ∧
    0.0014 < 14903.384 / BA - 1 ∧ 14903.384 / BA - 1 < 0.0015 ∧
    -0.0054 < (14903.384 / 6090.248) / (BA / BD) - 1 ∧
      (14903.384 / 6090.248) / (BA / BD) - 1 < -0.0053 := by
  obtain ⟨d1, d2⟩ := BD_bounds
  obtain ⟨a1, a2⟩ := BA_bounds
  norm_num at d1 d2 a1 a2 ⊢
  have hd : 0 < BD := by linarith
  have ha : 0 < BA := by linarith
  rw [rigidity_ratio]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [lt_sub_iff_add_lt, lt_div_iff hd]; nlinarith
  · rw [sub_lt_iff_lt_add, div_lt_iff hd]; nlinarith
  · rw [lt_sub_iff_add_lt, lt_div_iff ha]; nlinarith
  · rw [sub_lt_iff_lt_add, div_lt_iff ha]; nlinarith
  · norm_num
  · norm_num

end PaperProofs

end
