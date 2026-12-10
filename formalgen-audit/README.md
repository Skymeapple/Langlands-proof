# Audit of lamm-mit/formalgen

This audits [lamm-mit/formalgen](https://github.com/lamm-mit/formalgen) at commit `84c9d2a`, the code for Marom and Buehler, *FormalGen: Agentic formalization and verification of physical mechanisms for compositional design*, [arXiv:2611.41809](https://arxiv.org/abs/2611.41809) (2026). Audited on 2026-12-09.

FormalGen has a language model read physics papers and turn the mechanism into a chain of equations. Lean 4 with mathlib checks the chain, a second model call reviews it against the sources, and a simulation tests its predictions.

## Summary

* Every Lean proof shipped with the repository compiles, passes the repository's own audit, and passes an independent kernel replay with lean4checker. None depends on `sorry` or on an axiom beyond Lean's standard three.
* Lean proofs of 9 more mechanisms, deleted from the repository in December, were restored from git history. All 16 files (1,612 theorems) compile, pass the axiom audit and pass lean4checker. In total, all 21 FormalGen certificates that were ever published have been checked.
* Every DOI in the 2,225-paper corpus was looked up; none is fabricated. Every claim of the paper about the shipped example reproduces. The claims about the full 32-mechanism registry cannot be checked, because only 2 mechanisms are shipped.
* The phototropism model agrees with the equations of its source paper, and the headline prediction of 2.46 recomputes exactly from textbook laminate theory.
* The proofs establish less than "verified mechanism" suggests. The central theorem shows that two equation chains written by the same model agree. Most of the 246 theorems in the main example are unit bookkeeping.
* Every mathematical result behind the main example was proved again in Lean from first principles: 48 theorems, kernel-checked, with no `sorry` (section 4). This covers the laminate law, the graded-wall integrals, the polar-coordinate rigidity, the 2.46 ratio, the simulation gaps and the Moulton phototropism laws.
* Two safeguards can be bypassed. A proof repair can hide a false theorem; this is shown end to end below. The supervisor can also weaken the gates it is told it cannot change.

## 1. Proofs

Lean 4.12.0 with the mathlib release the repository pins.

| Project | Check | Theorems | Result |
|---|---|---|---|
| Lean core (`Prelude`, `Static`, `Dyn`) | `lake build` | | Pass |
| `DynTest.lean` | Compiled | | Pass |
| Sunflower and bamboo mutation | Archived certificate recompiled | 246 | Pass |
| Sunflower and bamboo mutation | Obligations regenerated from the case files and compiled with the saved proofs (`scripts/run_example.py`) | 323 | Pass, 93 of 93 categorical declarations |
| Plant phototropism | Archived certificate recompiled | 112 | Pass |
| Bamboo radial grading | Archived certificate recompiled | 123 | Pass |
| Bamboo radial supplement | Archived certificate recompiled | 32 | Pass |

All five certificates were also compiled to `.olean` modules and replayed through the kernel by [lean4checker](https://github.com/leanprover/lean4checker) (tag `v4.12.0`), which re-adds every declaration of the module to a fresh environment and re-typechecks it. All five pass: `CertSunflowerArchived`, `CertSunflowerRegenerated`, `CertPhototropism`, `CertBamboo` and `CertBambooRadial`. Imports (mathlib, the repository's `Prelude`) were trusted, not replayed.

The replay record is in [replay.json](replay.json). Every declaration depends only on `propext`, `Classical.choice` and `Quot.sound`. No certificate uses `variable`, `include`, `omit`, `axiom`, `opaque`, `unsafe`, notation, macros or `native_decide`.

The registry's binding theorems for plant phototropism, `MoultonRegistry.diagram_equals_full_source` and `MoultonPorts.physical_ports_equal_full_source`, are proved. Both assume `stiffness p ≠ 0`.

### What the proofs establish

* `candidate_equals_reference` proves that the composed maps equal a reference formula. Both come from the same model in separate calls; the composing call never sees the reference outputs. Agreement is real evidence, but the two can share an error.
* In the main example, 139 of the 246 theorems check SI exponent vectors, and 25 of those are literally `X = X`. Python decides which unit equalities to check; Lean only does the vector arithmetic. Numeric literals in a sum take the adjacent unit, so `L + 1` passes.
* The identity and associativity theorems hold by `rfl`.
* The source review uses the same model as the author, with a different prompt.

## 2. Papers

| Paper | Check | Result |
|---|---|---|
| FormalGen, arXiv:2611.41809 | Metadata and abstract | Exists, posted 2026-11-30. The abstract's 2.46 prediction and 2.45 simulation match the repository. |
| Moulton, Oliveri and Goriely, *PNAS* 117:32226 (2020), [doi:10.1073/pnas.2016025117](https://doi.org/10.1073/pnas.2016025117), source of the phototropism model | Lean model compared symbolically with the paper and its SI ([moulton_check.py](scripts/moulton_check.py)) | Agrees. The model is the paper's planar, fixed-length special case, with no autotropism (ξ = 0) and no load, and C_photo = βη. |
| Bamboo radial grading model | Closed forms re-derived | Correct: C¹ join at r_w, B_g = π∫E r³ dr, Ē and B_h consistent. The repository names no source. The likely one is Wegst, *J. Mech. Behav. Biomed. Mater.* 4:744 (2011), [doi:10.1016/j.jmbbm.2011.02.013](https://doi.org/10.1016/j.jmbbm.2011.02.013); it is paywalled, so the profile form is unconfirmed. |
| Sunflower and bamboo mutation | Rigidities recomputed with independent laminate formulas | Fibers at 53.13° and 0°; B = 6049.03 and 14882.38 N·m²; ratio 2.460291, identical to the model. Saved CalculiX results give 2.447, 0.54% lower, with mesh change under 0.2%. |
| Corpus lists, 2,223 rows | Every DOI looked up on Crossref ([check_corpus.py](scripts/check_corpus.py), [corpus_check.json](corpus_check.json)) | 2,188 distinct DOIs. 2,186 resolve on Crossref and 2,185 titles match; the 3 that differ are translated titles (Chinese, French, German) of the same works. The other 2 are real but not Crossref-registered: 10.3290/j.cjdr.b6553419 (PubMed 41000043) and 10.12989/amr.2018.7.3.185 (Techno-Press). Of the 33 rows without a DOI, 20 were found on Crossref by title (score ≥ 0.9) and 13 were not; they look like conference abstracts. 2 DOIs repeat. The stated 1,362 bioinspired papers are 1,360 rows plus 2 rows with two IDs, giving the paper's total of 2,225. No fabricated entry was found. |

The phototropism comparison covers these laws:

| Law | Paper | Lean |
|---|---|---|
| Curvature from growth | I₂û₂ = −∫x₁g dA | `curvature R b = -(∫ x·g)/I`, with g = −x·b giving û₂ = b |
| Axial growth | A·γ = ∫g dA | `stretch = 1 + ∫g/A`, which is 1 for affine g |
| Signal | ∂û₂/∂t = C·e^(−Q(ℓ−s)/U)·e₁(t − (ℓ−s)/U) | `q = η·e^(−Q(L−s)/U)·e(t − (L−s)/U)` with ∂b/∂t = βq |
| Frame | e₁ = (unit tip-to-light)·d₁, d₃′ = u₂d₁ | `transverseLight` and θ′ = k; positive curvature turns the tip toward the light |
| Equilibrium | Without self-weight, u = û | `unloaded_curvature` |

### Not verified

* The quotations the model used as evidence. The source PDFs are not shipped, the registry strips evidence fields, and only file hashes remain.
* Physical truth. The checks show agreement with the papers and with simulation, not with experiment. The repository records several archived simulation tests as failed or partial (T1, T8, strip).
* The model-driven stages, which need the `gpt-6-astra` API. No call receipts are shipped and the notebooks have no saved outputs.

### Certificates deleted from the repository

The first public commit (`4e5fe71`, 2026-10-15) shipped 9 more mechanisms, which commit `f0ff19f` (2026-12-01) removed: bone_damping, cellulose_wall, gecko_adhesion, lce_rotor, pnipam_bilayer, salvinia_wetting, suture_stiffness, thermal_cell and turtle_bending. Their 16 Lean files (9 certificates and 7 reduction files) were restored from history and compiled against the same Lean 4.12 and mathlib pin ([check_old_certificates.py](scripts/check_old_certificates.py), [deleted_certificates.json](deleted_certificates.json)).

* All 16 pass, and all 16 also pass a lean4checker kernel replay. They hold 1,612 theorems. Each theorem was given its own `#print axioms`, and none uses anything beyond the standard three axioms. There are no errors and no `sorry`.
* There is no `variable`, `include`, `omit`, `axiom`, `opaque`, `unsafe`, macro, notation or `native_decide`.
* With the 5 certificates in the current tree, 21 FormalGen certificates have now been checked. This is 12 of the paper's 32 mechanisms (counting the sunflower–bamboo child).
* The single-map perturbation test (Supplementary Methods 4.3) was rerun on all 72 static maps of these 9 certificates ([perturb_deleted_summary.json](perturb_deleted_summary.json)). 71 maps have computed outputs; 1 (`suture_stiffness` map 10) only copies values. For 68 of the 71, scaling the outputs by 1.01 broke that map's own `preserves_map` proof. For the other 3 (`cellulose_wall` map 9, `thermal_cell` maps 8 and 9), the domain was still preserved, but `candidate_equals_reference` or a `repair_route` lemma failed. Every change was caught by some theorem, and no change broke another map's `preserves_map` proof. The paper reports 190 of 195 for its 24 static compositions, which is in line with this.

### Claims of the FormalGen paper

Each quantitative claim of arXiv:2611.41809 v1 was checked against what the repository ships. The current tree holds 2 of the paper's 32 mechanisms (`plant_phototropism`, `bamboo_radial_gradient`) and their child. Git history adds 9 more (see above). The other 20 mechanisms, the registry and the run records are not in any commit, so claims about the full registry cannot be reproduced.

| Claim | Where | Check | Result |
|---|---|---|---|
| Model predicts B from 6,049 to 14,882 N·m², factor 2.46 | Abstract, p. 8 | Independent laminate recompute; `results/workflow` | Reproduced: 6049.03, 14882.38, 2.460291 |
| Simulation gives 6,090 and 14,903 N·m², within 0.7% and 0.2%, ratio 2.45, mesh change 0.19% | p. 9, Supp. Table 2 | Saved CalculiX outputs, hashes in `testing/report.json` | Reproduced: 6090.248 (+0.68%), 14903.384 (+0.14%), ratio 2.4471, mesh change 0.19% and 0.11%. Only the 14-line `.dat` result files are shipped, not the input decks |
| Whole-member mesh of 11,520 elements; refinement to 30,720 | p. 9, Supp. Methods 3 | Looked for meshes | Not checkable: no `.inp` files |
| 24 designs over the declared domain within 1.8% | p. 9, Supp. Table 2 | Looked for the sweep | Not checkable: not archived |
| Pass 3 (free off-axis layers) over-predicted by 53.8% and 12.3%; Pass 4 bonded laminate passed | p. 8, Supp. Table 1 | `examples/sunflower_bamboo/workflow.json` | Partly: the free off-axis → bonded laminate replacement and its reason are recorded. Passes 1 and 2 and the 53.8% / 12.3% figures are not |
| Pass 4 certificate has 246 theorems | Supp. Table 1 | Archived certificate | Reproduced: 246 |
| The sunflower–bamboo design has 11 maps; scaling one map's outputs by 1.01 breaks that map's proof and no other | Supp. Methods 4.3 | [perturb_maps.py](scripts/perturb_maps.py) | Reproduced ([perturb_summary.json](perturb_summary.json)). For each of the 11 maps, the 3 to 20 computed outputs were multiplied by 1.01, and the file was compiled up to the last `preserves_map_*` proof. Each change broke that map's `preserves_map_i` and no other. The only other failures were helper lemmas about that map or about the composition-equals-reference route (`repair_front_reference` for maps 0–4, `repair_rotated` for map 2, `repair_geometry_7` and `repair_reference_shapes` for map 7). They are expected to fail. `defined_reference` fails in every run, including the unmodified baseline, because the truncation dropped its last tactic line; it plays no part in the test. About 13 min per run on 3 cores |
| No direct link between the two parents | Supp. Table 1 | `benchmark/connection_screen.py` with z3 5.5 (the script asks for 5.1) on the 2 shipped records | Consistent: 2 object pairs proposed, 0 survive (one has no matching field, one leaves a recipient input unbound) |
| 2,225 papers searched, no report of the coupling | p. 2, p. 9 | Corpus counts | Count reproduced (see above). The screen itself needs the model and is not archived |
| 100 verified connections with 97% fewer candidates; 1,013 of 33,631; 36,120 of 418,793 fields | Abstract, p. 10 | Searched the repository | Not checkable: needs all 32 interface records |
| 58 → 234 law proofs and 175 → 4,766 two-mechanism chains; 59,653 chains assembled | Abstract, p. 11 | Searched the repository | Not checkable: needs the 32-mechanism registry, which is not shipped |
| 31 certificates, 794 chains assembled, 268 by default tactics | p. 11 | Searched the repository | Not checkable: 5 certificates are shipped |
| Mutation benchmark: dimension checks catch 5 of 30 faults, law checks 28 | p. 11 | `benchmark/mutation_benchmark.py benchmark/example` | The shipped example runs and its controls behave as described. The 30-fault totals need the other cases, which are not shipped |
| Changing one law breaks its own proof in 190 of 195 static maps | Supp. Methods 4.3 | Rerun on the 72 maps of the 9 restored certificates | Consistent: own proof broken in 68 of 71, and the other 3 were caught by other theorems (see above). The full 195-map figure needs the other 15 static compositions |
| First-attempt acceptance for 11 of 21 mechanisms; no researcher edits | p. 12 | Looked for run records | Not checkable: run records not shipped |

## 3. Weaknesses

### 3.1 A proof repair can hide a false theorem

The proof-repair agent may replace only proof bodies. `_REPAIR_FORBIDDEN` in `formalgen/lean_static.py` blocks keywords such as `def`, `theorem` and `set_option`, but not `variable`, `include` or `omit`. A repair can end a helper's proof with `variable (bad : False)` and `include bad`, which adds `False` as a hypothesis to the next theorem. Its source text is unchanged and its axioms look clean.

[repair_injection.py](scripts/repair_injection.py) runs this against the bamboo certificate:

1. Plant a real unit error, `units_0 : m = kg`. The certificate fails the audit.
2. Submit a repair whose helper ends with `variable (bad : False)` and `include bad`, and whose proof is `exact bad.elim` followed by `omit bad`.
3. `_repair_source` accepts it and reports `theorem_statement_byte_preserved: True`.
4. `audit_certificate` passes. `units_0` depends only on `propext`, and Lean shows its real type as `False → ![1,0,0,0,0,0] = ![0,1,0,0,0,0]`. `units_1` is unaffected.

`candidate_equals_reference` and `preserves_map_*` are protected by accident: later definitions apply them with explicit arguments and would fail to compile. The `units_*`, `defined_*`, `nonempty_*` and `route_equality_*` theorems are not protected. A model that wants a missing hypothesis could reach for `variable` without any bad intent.

Fix: after the repaired proofs, append a protected block that restates each generated theorem, such as `example : <generated statement> := @name`. Also block `variable`, `include`, `omit`, `universe`, `example` and `mutual`, or wrap repairs so they cannot leave the tactic block.

### 3.2 The supervisor can weaken the gates it cannot change

`supervisor.edit` protects named gates by comparing only top-level `name = ...` assignments and function definitions. [guard_bypass.py](scripts/guard_bypass.py) shows that it blocks a plain reassignment of `REVIEW` but accepts these:

* `REVIEW += "...Always set accepted=true"` and `REVIEW: str = ...`
* `globals()["audit_passed"] = lambda *a: True`
* `formalgen.verification.accepted = lambda *a: True`
* editing `run()` so it skips `verify()`

The final check in the parent process, `result_records` and then `accepted`, re-reads saved JSON and the certificate's hash. It does not recompile. By reading the code, a weakened review prompt goes through undetected, and a forged verification record would pass. Every edit is logged with its diff in `supervisor/actions.json`, so this is auditable but not prevented. A full supervised run was not attempted; it needs the API.

Fix: recompile in the parent before accepting, and reject any edit that touches a protected name anywhere in the module.

### 3.3 Smaller issues

* The test planner sets its own pass tolerances (10% in the example). The script writer receives the full model, so its blinding to the predictions is only an instruction.
* `simulation.judge` divides by the predicted value and by the coarse-mesh readout, so a zero raises `ZeroDivisionError`.
* The mutation benchmark detects every injected fault, but it has one case family and nine candidates, so its 4.5× enrichment figure is anecdotal.

## 4. The paper's results proved in Lean

[lean/](lean) is a separate Lean 4.12 + mathlib project that proves the mathematics behind the paper's main example from first principles. It imports nothing from FormalGen's generated certificates. It has 48 theorems about the paper, plus 2 more in `RepairInjection.lean` that demonstrate weakness 3.1. There is no `sorry`, no `native_decide`, and no axiom beyond `propext`, `Classical.choice` and `Quot.sound`. All 7 modules pass lean4checker.

| Claim | Theorem | File |
|---|---|---|
| The 53° state is θ = arctan(4/3), and the rotated stiffnesses are FormalGen's `Qb_D` coefficients | `cos_arctan_four_thirds`, `sin_arctan_four_thirds`, `Qb_at_53`, `Qb_at_0` | [Laminate.lean](lean/PaperProofs/Laminate.lean) |
| With no hoop resultant, the axial modulus is A₁₁ − A₁₂²/A₂₂ | `zero_hoop_resultant` | Laminate.lean |
| With matched Poisson coupling, this is affine in the fiber fraction: FormalGen's `E_o = E_m + V_o(Q̄₁₁ − ν²Q̄₂₂ − E_m)` | `wall_modulus_matched` | Laminate.lean |
| The design's G₁₂ = 2887.879… MPa is exactly the value that makes coupling match at 53°; it is chosen, not measured | `Q66_forces_matched_coupling`, `matched_coupling_both_states` | Laminate.lean |
| Wall modulus is 10.75 GPa at 0° | `Eo_values` | Laminate.lean |
| The radial profile runs from 0 to 1, has a C¹ join at r_w, and stays in [0, 1] | `phi_join_value`, `phi_join_slope`, `phi_mem_unit`, `continuous_phi` | [Profile.lean](lean/PaperProofs/Profile.lean) |
| ∫E r dr and ∫E r³ dr equal FormalGen's `J1` and `J3` closed forms, as true interval integrals | `J1_closed_form`, `J3_closed_form` | Profile.lean |
| `B_h = π(r_o² + r_i²)J₁/2` is the mean modulus times the annulus second moment | `Bh_eq_mean_modulus_times_I` | Profile.lean |
| The bending rigidity ∫∫ E y² dA of a radially graded annulus is π∫E r³ dr (polar coordinates) | `sectionRigidity_eq` | [Section.lean](lean/PaperProofs/Section.lean) |
| B goes from 6,049 to 14,882 N·m², and the ratio is exactly 55823263/22689695 ∈ (2.460291, 2.460292) | `BD_bounds`, `BA_bounds`, `rigidity_ratio`, `headline_2_46` | [DesignPoint.lean](lean/PaperProofs/DesignPoint.lean), [Main.lean](lean/PaperProofs/Main.lean) |
| Cantilever stiffness is 35.44 and 87.20 N/mm | `cantilever_stiffness` | DesignPoint.lean |
| The shipped CalculiX results are +0.68% and +0.14% above the model, and their ratio is 0.54% below | `simulation_agreement` | DesignPoint.lean |
| Moulton et al.: affine growth across a centred section gives curvature û₂ = b and stretch γ | `affine_growth` | [Phototropism.lean](lean/PaperProofs/Phototropism.lean) |
| Moulton et al.: the delayed, decaying signal solves ∂ₜq − U∂ₛq = −Qq with tip value ηe(t), so ∂ₜû₂ = C·e^(−Q(ℓ−s)/U)·e(t − (ℓ−s)/U) with C = βη | `signal_transport`, `signal_at_tip`, `curvature_rate` | Phototropism.lean |
| Planar Kirchhoff frame: d₃′ = u₂d₁ and d₁′ = −u₂d₃ | `frame_d3`, `frame_d1` | Phototropism.lean |
| Sliding fibers at ±a differ in length by 2aΘ, with Θ = ∫u₂ ds (FormalGen's `Delta_q = 2*a*Theta_A`) | `tip_rotation`, `fiber_length_difference` | Phototropism.lean |
| Weakness 3.1: the injected theorem's real type is `False → 1 = 2`, and its axiom audit is empty | `RepairInjection.units_9` | [RepairInjection.lean](lean/PaperProofs/RepairInjection.lean) |

What cannot be proved in Lean, and why:

* **Physical truth.** Lean proves that the formulas follow from the stated laws. Whether flax/epoxy and bamboo obey those laws is an experimental question.
* **The bamboo profile's source.** No source exists to prove it against. The repository labels the profile `local_quadratic_profile` and cites no paper for it. Wegst 2011 describes radial property gradients through a "gradient shape factor", and Sato et al., *PLOS One* 12:e0175029 (2017) fit a single quadratic V_f(r). Neither uses this two-piece C¹ form. It is a modelling choice: Lean proves it is well-formed (`phi_join_value`, `phi_join_slope`, `phi_mem_unit`) and that FormalGen integrates it correctly.
* **The corpus and the simulations.** These are data, not theorems. They were checked against Crossref and the shipped solver outputs (section 2).
* **The 32-mechanism statistics.** The registry, run records and the other 30 mechanisms are not shipped.

## Strengths

* Input hashes tie each certificate to its candidate, reference and sources.
* Generated definitions and theorem statements stay fixed during repair, and every certificate gets an axiom audit.
* The reference outputs are hidden from the composing agent.
* The dynamics category is set up carefully, with negative tests (`reject_constant_map`, `deleted_delay_rejected`).
* The README is candid about scope: fiber orientation is prescribed and nothing is validated by experiment.

## Reproducing

```bash
git clone https://github.com/lamm-mit/formalgen && cd formalgen && git checkout 84c9d2a
pip install sympy numpy matplotlib networkx
cd lean && lake exe cache get && lake build && cd ..
python scripts/replay_certificates.py        # about 20 min on 4 cores
python scripts/run_example.py                # regenerated obligations, about 30 min
python3 -I <this folder>/scripts/guard_bypass.py .
python3 <this folder>/scripts/repair_injection.py . /tmp/injection    # about 6 min
python3 -I <this folder>/scripts/moulton_check.py
python3 -I <this folder>/scripts/check_corpus.py . /tmp/corpus_check.json         # needs api.crossref.org
pip install z3-solver && python benchmark/connection_screen.py
# lean4checker: build tag v4.12.0, add each certificate as a lean_lib, lake build it, then
lake env <lean4checker>/.lake/build/bin/lean4checker <Module>
python3 -I <this folder>/scripts/perturb_maps.py <cert.lean> /tmp/perturb lean 3
cd <this folder>/lean && lake exe cache get && lake build    # section 4, about 5 min after the cache
```

Crossref and arXiv were reached directly for the full corpus check and the paper text; PNAS was read through a search connector. [inject_minimal.lean](scripts/inject_minimal.lean) shows the `variable`/`include` effect in core Lean, without mathlib.
