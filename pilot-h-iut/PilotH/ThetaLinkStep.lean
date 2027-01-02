/-
Pilot H: the logical shape of the step "IUT III, Theorem 3.11 ⇒ Corollary 3.12".

This file is an independent, Mathlib-only cross-check of the abstract structure of the
disputed step, written from the published sources (IUT III §3; Scholze–Stix 2018;
LANA interim report, July 2026, §§8–10). It does NOT verify IUT and it does not formalize
any anabelian object. Every hypothesis that stands for a claim of IUT is a named `Prop`
visible in the theorem statements.

Model. Only log-volumes are kept (real numbers).
* `a = |log q| > 0`  : the q-pilot has log-volume `-a` in the codomain Hodge theater.
* `s = (ℓ*+1)(2ℓ*+1)/6` : the Θ-pilot has log-volume `-s·a` in the domain Hodge theater
  (the Gaussian factor `∑ j² / ℓ*`, `j = 1..ℓ*`).
* `C ≥ 0` : the bound on the log-volume growth caused by the indeterminacies Ind1–Ind3
  (computed in IUT IV, Theorem 1.10; here just a parameter).
* A *transport* `κ : ℝ → ℝ` of log-volumes from the domain theater to the codomain theater.
  Mono-analytic (additive, Haar-scaling) identifications move log-volumes by a constant:
  `κ x = x + d`. `d` is the *distortion*.

Statements.
* `cor312_of_compat`     : (9-1)-type compatibility + zero distortion ⇒ `(s-1)·a ≤ C`,
                           which is the Corollary 3.12 shape (and gives ABC via IUT IV).
* `hexagon`              : if the transport is the one induced by the Θ-link itself
                           (it sends the Θ-pilot to the q-pilot), then `d = (s-1)·a`, so it
                           has zero distortion iff `s = 1` (Scholze–Stix).
* `compat_of_linkTransport` : with the link-induced transport, the compatibility holds for
                           every `a, s, C ≥ 0`, so it carries no information (it yields only
                           `-a ≤ -a + C`).
* `not_derivable`        : there are parameters with `s > 1`, `a > 0`, `C ≥ 0` where the
                           compatibility holds for some transport and `(s-1)·a ≤ C` fails.
                           So the conclusion needs *both* zero distortion and compatibility
                           for the same transport, and for `s > 1` no transport induced by
                           the Θ-link has both.
-/
import Mathlib

namespace PilotH

/-- The Gaussian scale factor `s(ℓ*) = (ℓ*+1)(2ℓ*+1)/6 = (∑_{j=1}^{ℓ*} j²)/ℓ*`. -/
noncomputable def sFactor (l : ℕ) : ℝ := ((l : ℝ) + 1) * (2 * (l : ℝ) + 1) / 6

theorem sFactor_eq_sum (l : ℕ) (hl : 0 < l) :
    sFactor l = (∑ j ∈ Finset.Icc 1 l, ((j : ℕ) : ℝ) ^ 2) / l := by
  have key : ∀ n : ℕ, (∑ j ∈ Finset.Icc 1 n, ((j : ℕ) : ℝ) ^ 2) =
      (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / 6 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      push_cast
      ring
  rw [key, sFactor]
  have : (l : ℝ) ≠ 0 := by exact_mod_cast hl.ne'
  field_simp

theorem one_lt_sFactor {l : ℕ} (hl : 2 ≤ l) : 1 < sFactor l := by
  have h : (2 : ℝ) ≤ l := by exact_mod_cast hl
  unfold sFactor
  rw [lt_div_iff₀ (by norm_num)]
  nlinarith

theorem sFactor_one : sFactor 1 = 1 := by norm_num [sFactor]

/-- A mono-analytic transport of log-volumes: translation by the distortion `d`. -/
structure Transport where
  d : ℝ

namespace Transport
/-- The transport map on log-volumes. -/
def map (κ : Transport) (x : ℝ) : ℝ := x + κ.d

/-- **Zero distortion** (the log-volume compatibility of IUT III, Prop. 3.9 / Cor. 3.12
Step (x), read as: the transport preserves log-volumes). -/
def NoDistortion (κ : Transport) : Prop := κ.d = 0
end Transport

/-- Data of the step: q-pilot size `a`, Gaussian factor `s`, indeterminacy bound `C`. -/
structure StepData where
  a : ℝ
  s : ℝ
  C : ℝ
  a_pos : 0 < a
  one_le_s : 1 ≤ s
  C_nonneg : 0 ≤ C

namespace StepData

variable (D : StepData)

/-- log-volume of the q-pilot (codomain theater). -/
def qVol : ℝ := -D.a
/-- log-volume of the Θ-pilot (domain theater). -/
def thetaVol : ℝ := -(D.s * D.a)

/-- **(9-1)-type compatibility** (LANA, §9.2): the output of the multiradial algorithm,
i.e. the transported Θ-pilot enlarged by the indeterminacies (growth `c ∈ [0, C]`),
represents the q-pilot. -/
def Compat (κ : Transport) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ c ≤ D.C ∧ κ.map D.thetaVol + c = D.qVol

/-- The Corollary 3.12 shape: `-|log q| ≤ -|log Θ| + C`, i.e. `(s - 1)·a ≤ C`. -/
def Cor312 : Prop := (D.s - 1) * D.a ≤ D.C

theorem cor312_iff : D.Cor312 ↔ D.qVol ≤ D.thetaVol + D.C := by
  unfold Cor312 qVol thetaVol
  constructor <;> intro h <;> nlinarith

/-- **Mochizuki's direction.** Compatibility and zero distortion for the same transport give
the Corollary 3.12 inequality. -/
theorem cor312_of_compat (κ : Transport) (h0 : κ.NoDistortion) (hc : D.Compat κ) :
    D.Cor312 := by
  obtain ⟨c, hc0, hcC, hc⟩ := hc
  unfold Transport.NoDistortion at h0
  unfold Transport.map thetaVol qVol at hc
  unfold Cor312
  rw [h0] at hc
  nlinarith

/-- The transport induced by the Θ-link: it identifies the Θ-pilot of the domain with the
q-pilot of the codomain (the link is an isomorphism of pointed value-group lines). -/
def linkTransport : Transport := ⟨D.qVol - D.thetaVol⟩

theorem linkTransport_map_theta : D.linkTransport.map D.thetaVol = D.qVol := by
  simp [linkTransport, Transport.map]

/-- **Hexagon (Scholze–Stix).** The link-induced transport has distortion `(s-1)·a`. -/
theorem hexagon : D.linkTransport.d = (D.s - 1) * D.a := by
  simp [linkTransport, qVol, thetaVol]; ring

/-- The link-induced transport has zero distortion iff `s = 1`. -/
theorem noDistortion_link_iff : D.linkTransport.NoDistortion ↔ D.s = 1 := by
  unfold Transport.NoDistortion
  rw [hexagon]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h | h
    · linarith
    · exact absurd h D.a_pos.ne'
  · intro h; rw [h]; ring

/-- With the link-induced transport the compatibility always holds (take `c = 0`): it is
satisfied for every choice of `a, s, C`, so by itself it carries no information. -/
theorem compat_of_linkTransport : D.Compat D.linkTransport :=
  ⟨0, le_refl _, D.C_nonneg, by rw [add_zero, linkTransport_map_theta]⟩

/-- Compatibility for the link-induced transport gives only the trivial `-a ≤ -a + C`. -/
theorem compat_link_conclusion : D.qVol ≤ D.linkTransport.map D.thetaVol + D.C := by
  rw [linkTransport_map_theta]; linarith [D.C_nonneg]

/-- Compatibility pins down the distortion up to `C`: `d ∈ [(s-1)a - C, (s-1)a]`. -/
theorem compat_iff_distortion (κ : Transport) :
    D.Compat κ ↔ (D.s - 1) * D.a - D.C ≤ κ.d ∧ κ.d ≤ (D.s - 1) * D.a := by
  unfold Compat Transport.map thetaVol qVol
  constructor
  · rintro ⟨c, h0, hC, h⟩
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    refine ⟨(D.s - 1) * D.a - κ.d, by linarith, by linarith, by ring⟩

/-- Hence: compatibility + zero distortion ⇔ Corollary 3.12 (the "shadow"/circularity
observation of LANA §10.3): the two hypotheses together are exactly the conclusion. -/
theorem exists_compat_noDistortion_iff :
    (∃ κ : Transport, κ.NoDistortion ∧ D.Compat κ) ↔ D.Cor312 := by
  constructor
  · rintro ⟨κ, h0, hc⟩; exact D.cor312_of_compat κ h0 hc
  · intro h
    refine ⟨⟨0⟩, rfl, ?_⟩
    rw [compat_iff_distortion]
    unfold Cor312 at h
    constructor
    · show (D.s - 1) * D.a - D.C ≤ 0; linarith
    · show (0:ℝ) ≤ (D.s - 1) * D.a
      exact mul_nonneg (by linarith [D.one_le_s]) D.a_pos.le

end StepData

/-- **Non-derivability.** For `ℓ* = 2` (`s = 5/2`), `a = 1`, `C = 0`: the compatibility
holds for the link-induced transport, the structural hypotheses hold, and Corollary 3.12
fails. So Corollary 3.12 does not follow from compatibility alone; it needs a transport that
is both compatible and distortion-free, and for `s > 1` the link-induced one is not. -/
theorem not_derivable :
    ∃ D : StepData, 1 < D.s ∧ D.Compat D.linkTransport ∧ ¬ D.linkTransport.NoDistortion ∧
      ¬ D.Cor312 := by
  refine ⟨⟨1, sFactor 2, 0, one_pos, (one_lt_sFactor le_rfl).le, le_rfl⟩,
    one_lt_sFactor le_rfl, StepData.compat_of_linkTransport _, ?_, ?_⟩
  · rw [StepData.noDistortion_link_iff]
    exact (one_lt_sFactor le_rfl).ne'
  · unfold StepData.Cor312
    have := one_lt_sFactor (l := 2) le_rfl
    simp only
    nlinarith

/-- For `s > 1` no transport is both link-induced and distortion-free. -/
theorem no_link_transport_noDistortion (D : StepData) (hs : 1 < D.s) :
    ¬ D.linkTransport.NoDistortion := by
  rw [StepData.noDistortion_link_iff]; exact hs.ne'

/-- The numerical content of the conclusion: `a ≤ C / (s - 1)` for `s > 1`. With
`s = sFactor ℓ*`, this is the bound that IUT IV turns into Szpiro/ABC. -/
theorem cor312_bound (D : StepData) (hs : 1 < D.s) :
    D.Cor312 ↔ D.a ≤ D.C / (D.s - 1) := by
  unfold StepData.Cor312
  rw [le_div_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

end PilotH
