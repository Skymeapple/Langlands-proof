/-
Capstone: the paper's headline prediction, stated from first principles.

The fiber-aligned (0°) and diagonal (arctan 4/3 ≈ 53.13°) states of the sunflower–bamboo
wall have bending rigidities ∫∫ E y² dA over the graded annulus. With the laminate law
(matched coupling, zero hoop resultant) and the C¹ radial profile, their ratio is
exactly 55823263/22689695 ≈ 2.4602915, the "2.46-fold increase" of arXiv:2611.41809.
-/
import PaperProofs.DesignPoint
import PaperProofs.Section
import PaperProofs.Phototropism

open Real

noncomputable section

namespace PaperProofs

theorem BD_is_section_rigidity :
    BD = sectionRigidity (Emod Em (EoD - Em) ri rw ro) ri ro := by
  rw [sectionRigidity_eq _ _ _ (by norm_num [ri]) (by norm_num [ri, ro])]
  rfl

theorem BA_is_section_rigidity :
    BA = sectionRigidity (Emod Em (EoA - Em) ri rw ro) ri ro := by
  rw [sectionRigidity_eq _ _ _ (by norm_num [ri]) (by norm_num [ri, ro])]
  rfl

/-- The paper's headline prediction. -/
theorem headline_2_46 :
    sectionRigidity (Emod Em (EoA - Em) ri rw ro) ri ro /
        sectionRigidity (Emod Em (EoD - Em) ri rw ro) ri ro = 55823263 / 22689695 ∧
      2.460291 < (55823263 / 22689695 : ℝ) ∧ (55823263 / 22689695 : ℝ) < 2.460292 := by
  rw [← BA_is_section_rigidity, ← BD_is_section_rigidity, rigidity_ratio]
  norm_num

end PaperProofs

end

#print axioms PaperProofs.headline_2_46
#print axioms PaperProofs.simulation_agreement
#print axioms PaperProofs.cantilever_stiffness
#print axioms PaperProofs.wall_modulus_matched
#print axioms PaperProofs.Q66_forces_matched_coupling
#print axioms PaperProofs.Qb_at_53
#print axioms PaperProofs.J1_closed_form
#print axioms PaperProofs.J3_closed_form
#print axioms PaperProofs.phi_mem_unit
#print axioms PaperProofs.Bh_eq_mean_modulus_times_I
#print axioms PaperProofs.sectionRigidity_eq
#print axioms PaperProofs.affine_growth
#print axioms PaperProofs.signal_transport
#print axioms PaperProofs.frame_d3
#print axioms PaperProofs.frame_d1
#print axioms PaperProofs.fiber_length_difference
