# Audit of lamm-mit/formalgen

This audits [lamm-mit/formalgen](https://github.com/lamm-mit/formalgen) at commit `84c9d2a`, the code for Marom and Buehler, *FormalGen: Agentic formalization and verification of physical mechanisms for compositional design*, [arXiv:2611.41809](https://arxiv.org/abs/2611.41809) (2026). Audited on 2026-12-09.

FormalGen has a language model read physics papers and turn the mechanism into a chain of equations. Lean 4 with mathlib checks the chain, a second model call reviews it against the sources, and a simulation tests its predictions.

## Summary

* Every Lean proof shipped with the repository compiles and passes the repository's own audit. None depends on `sorry` or on an axiom beyond Lean's standard three.
* The phototropism model agrees with the equations of its source paper, and the headline prediction of 2.46 recomputes exactly from textbook laminate theory.
* The proofs establish less than "verified mechanism" suggests. The central theorem shows that two equation chains written by the same model agree. Most of the 246 theorems in the main example are unit bookkeeping.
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
| Corpus lists, 2,223 rows | Format, duplicates, counts, and 20 random DOIs on Crossref | All 20 sampled DOIs resolve; all 19 titles visible in the responses match. 33 rows have no DOI and 2 DOIs repeat. The stated 1,362 bioinspired papers equal 1,360 rows plus 2 rows with two IDs. |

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
```

The network policy here blocked Crossref, arXiv and PNAS, so paper metadata and text were read through a search connector. [inject_minimal.lean](scripts/inject_minimal.lean) shows the `variable`/`include` effect in core Lean, without mathlib.
