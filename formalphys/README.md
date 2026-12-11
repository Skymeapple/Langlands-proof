# FormalPhys: a Lean 4 physics library in FormalGen's architecture

FormalPhys reuses the design of [lamm-mit/formalgen](https://github.com/lamm-mit/formalgen):

- typed objects;
- laws that carry a proof they preserve the object's admissible domain;
- composition of laws;
- certificates audited with `#print axioms`.

This library applies that design to physics. It also fixes the weakness found in the audit (`../formalgen-audit/README.md`).

Every result here is a theorem checked by the Lean kernel, and the simulators are the same functions the theorems are about.

## Architecture (FormalGen → FormalPhys)

| FormalGen concept | FormalPhys | File |
|---|---|---|
| typed variable / physical quantity | `Q d`: a real number indexed by a dimension `d : Dim ≅ ℤ⁷` (L M T I Θ N J). The type checker rejects `length + time` and `length + 1` (`#check_failure`). | `Units.lean` |
| mechanism object with a domain | `Obj` (carrier + `valid` predicate) | `Mechanism.lean` |
| map + domain-preservation proof | `Law A B` (map + `preserves`) | `Mechanism.lean` |
| composition of maps | `Law.comp`; `Obj`/`Law` form a Mathlib `Category` | `Mechanism.lean` |
| composite mechanism (sunflower/bilayer) | thermal expansion → section balance → tip deflection, composed into `actuator` and certified admissible | `Bilayer.lean` |
| certificate + axiom audit | `Audit.lean` checks the axioms of every theorem in every module automatically | `Audit.lean` |

**Fixing the audit weakness.** In FormalGen, a numeric literal such as `1` in `L + 1` silently takes on any meaning. Here quantities carry their dimension in their type, so ill-dimensioned formulas don't elaborate. Dimensional identities are checked by `decide`, e.g. `newton_dims : force = mass + acceleration`.

## What is proved (622 named theorems)

The unifying layer is described in [`FRONTIERS.md`](FRONTIERS.md): every theory is an instance of one `Theory` structure (`Foundation.lean`), and that file also maps each frontier area of physics to what is proved, what is formalizable next, and what is open.

| Domain | Theorems |
|---|---|
| Units | `newton_dims`, `kinetic_dims`, `work_dims`, `pV_dims`, `qV_dims` |
| Mechanics | `free_fall`; harmonic oscillator solves `x'' = -ω²x` (`osc_solves`) with conserved energy (`osc_energy`); `spring_energy_conserved`; damped energy decays at rate `-c v²` (`damped_energy_rate`); `angular_momentum_conserved` (central force) |
| Analytical mechanics, general (`Lagrangian.lean`) | Noether: for **any** differentiable time-independent Lagrangian `L(q,v)`, the energy `v ∂L/∂v − L` is conserved along Euler–Lagrange solutions (`noether_energy`); **any** Hamiltonian is conserved under Hamilton's equations (`hamiltonian_conserved`); the oscillator Lagrangian meets the hypotheses (`oscillator_lagrangian_deriv`) |
| Electromagnetism, 3-D | a plane wave satisfies Gauss, Faraday and Ampère in vacuum (`maxwell_profile`, `maxwell_vacuum_plane_wave`) and Poynting energy conservation `∂ₜu + ∂_z S = 0` (`poynting_conservation`) |
| Numerical integrators | explicit Euler energy grows by exactly `(1+h²ω²)ⁿ` (`euler_energy_iter`); symplectic Euler exactly conserves the modified energy `v²+ω²x²−hω²xv` (`symplectic_invariant_iter`), so the true energy stays bounded for all time when `hω<2` (`symplectic_bounded`); forward Euler decay is stable for `0 ≤ hk ≤ 2` (`decay_stable`) and diverges as `(1−hk)ⁿ` with `\|1−hk\|>1` for `hk > 2` (`decay_unstable`) |
| Heat / diffusion | exact Fourier mode `e^{−κa²t} sin ax` (`heat_mode`); the FTCS scheme satisfies a discrete maximum principle for `r ≤ 1/2` (`heat_max_principle_iter`), conserves total heat exactly on a periodic grid `ZMod n` (`heat_conserved_iter`), and is unstable for `r > 1/2`, where the checkerboard mode grows by `\|1−4r\|ⁿ` (`heat_checkerboard`, `heat_unstable`) |
| Waves | d'Alembert: `f(x−ct)+g(x+ct)` solves the wave equation (`dalembert`) |
| Structures | cantilever beam: `w(0)=0`, `w' = Px(2L−x)/(2EI)` (so `w'(0)=0`), `EI w''=P(L−x)`, tip deflection `PL³/(3EI)` (`cantilever_solution`) |
| Circuits | `q₀e^{−t/RC}` solves `R q' + q/C = 0` (`rc_discharge`); RLC energy decays at rate `−R i²` (`rlc_energy`) |
| Thermodynamics | isothermal work `∫nRT/V dV = nRT log(V₂/V₁)` (`isothermal_work`); Carnot efficiency `1−T_c/T_h` lies in `[0,1)` and is `0` iff `T_c=T_h` (`carnot_bounds`); isothermal expansion strictly increases entropy, `nR log(V₂/V₁) > 0` (`isothermal_entropy`) |
| Composite (bilayer) | section force and moment computed by integration (`sectionForce_eq`, `sectionMoment_eq`); equilibrium ⇔ `κ = 3(ε₂−ε₁)/(4t)` (`bilayer_equilibrium`); the composed actuator gives `δ = 3(α₂−α₁)ΔTℓ²/(8t)` (`actuator_formula`) and is admissible (`actuator_admissible`); matches Timoshenko for equal layers (`timoshenko_equal_layers`) |
| Special relativity (`Modern.lean`, c=1) | a Lorentz boost preserves `t²−x²` (`lorentz_interval`); velocity addition of sub-light speeds stays below light speed (`velocity_addition_subluminal`); `E²−p²=m²` (`energy_momentum`); time dilation `τ ≤ γτ` (`time_dilation`) |
| Quantum mechanics (ħ=m=1) | particle in a box: `sin(nπx/L)` vanishes at both walls and has `−ψ''=(nπ/L)²ψ` (`box_eigenstate`); harmonic-oscillator ground state `e^{−x²/2}` has energy ½ (`qho_ground_state`); `e^{−iEt}ψ₀` solves `iψ'=Eψ` and preserves `\|ψ\|` (`stationary_state`) |
| Nonlinear dynamics | logistic solution solves `x'=rx(1−x)` (`logistic_solution`); Lotka–Volterra first integral is conserved (`lotka_volterra_invariant`) |
| Electromagnetism | 1-D vacuum plane wave satisfies Faraday/Ampère (`em_plane_wave`); Coulomb force sign (`coulomb_sign`) |
| General relativity (`Frontier.lean`, G=c=1) | Schwarzschild horizon at `r=2M`; the static region is exactly `r>2M` (`schwarzschild_horizon`); static clocks run slow, `0<√f<1` (`gravitational_redshift`); photon sphere at `r=3M` (`photon_sphere`) |
| Gravitation | Kepler's third law for circular orbits (`kepler_third_law`); escape velocity (`escape_velocity`) |
| Statistical mechanics | Boltzmann probabilities sum to 1 (`boltzmann_normalized`); two-level mean energy lies in `[0, ε/2)` (`two_level_energy`); Boyle's law (`boyle`) |
| Optics | total internal reflection: no refracted ray when `n₁ sin θ₁ > n₂` (`total_internal_reflection`); thin lens at `2f` images at `2f` with magnification `−1` (`thin_lens_2f`) |
| Einstein equations, reduced (`Fields.lean`) | for a static spherically symmetric metric, the vacuum field equations reduce to `(r f)' = 1`; Schwarzschild solves it (`schwarzschild_vacuum`), and every solution on `r>0` is `1−2M/r` (`reduced_vacuum_unique`, a Birkhoff-type uniqueness; the reduction itself is stated, not derived from curvature) |
| Quantum operators on ℂ² | Pauli matrices square to 1 (`pauli_sq`), satisfy `[σx,σy] = 2iσz` (`pauli_commutator`) and are Hermitian (`pauli_hermitian`) |
| Quantum mechanics on any Hilbert space (`Hilbert.lean`, infinite-dimensional included) | observables have real eigenvalues (`observable_eigenvalue_real`) and orthogonal eigenvectors (`observable_eigenvectors_orthogonal`); expectation values are real (`expectation_real`); Robertson–Heisenberg uncertainty `\|⟨[A,B]⟩\| ≤ 2‖Aψ‖‖Bψ‖` (`robertson_uncertainty`), applicable to centred observables (`centred_symmetric`, `centred_commutator`); unitary evolution preserves amplitudes and norm (`unitary_preserves`); Born rule: probabilities sum to `‖ψ‖²` (`born_rule`) |
| Navier–Stokes exact solutions (`Fluids.lean`) | plane Poiseuille flow (no-slip, `μu''=−G`, `poiseuille`); Couette flow (`couette`); the Taylor–Green vortex is incompressible (`tg_incompressible`) and satisfies the x-momentum equation (`tg_momentum_x`), with every partial derivative proved (`tg_u_t`, `tg_u_x`, `tg_u_xx`, `tg_u_y`, `tg_u_yy`, `tg_v_y`, `tg_p_x`) |
| Surface curvature | for `ds²=dr²+g²dθ²`, `K=−g''/g` (`gaussK`, **derived** in `Riemann.lean`): sphere `K=1/R²` (`sphere_curvature`), plane `K=0` (`plane_curvature`), hyperbolic plane `K=−1` (`hyperbolic_curvature`) |
| Riemann curvature from the metric (`Riemann.lean`) | metric, inverse (`metric_inverse`), Christoffel symbols from the general index formula (`christoffel_011`, `christoffel_101`, `christoffel_110`, `christoffel_zero`), their radial derivative (`d_christoffel_011`), the Riemann tensor from its general formula (`riemann_0101`: `R⁰₁₀₁ = −g g''`), and the Gaussian curvature `R₀₁₀₁/det g = −g''/g` (`gaussian_curvature`); end-to-end, the unit sphere has curvature 1 (`unit_sphere_from_metric`) |
| 4-D general relativity (`Einstein.lean`) | from the general index formulas (inverse-metric derivative, Christoffel symbols and their derivatives, Riemann, Ricci) applied to the Schwarzschild metric's values and first and second derivatives at an arbitrary point: all 16 Ricci components vanish for `f = 1−2M/r` (`schwarzschild_ricci_flat`), so `G_μν = 0`; Christoffel tables proved entry by entry (`dgi_eq`, `Γ_eq`, `dΓ_eq`, `ricci_eq`); the derivative values are checked by `HasDerivAt` (`lapse_derivs`, `g_rr_derivs`, `g_φφ_derivs`) |
| Unified foundation (`Foundation.lean`) | one `Theory` structure (state space, time, flow with the composition law); conservation laws, symmetries, theory morphisms (a category, with pullback of conserved quantities), coupling (additive conserved quantities), and discrete criteria for conservation, dissipation and symmetry; instances: symplectic integration, periodic heat, numerical decay, free motion with Galilean symmetry, quantum phase evolution with probability conservation and U(1) symmetry |
| Liouville (`Liouville.lean`) | symplectic Euler for **any** separable Hamiltonian `T(p)+V(q)` has Jacobian determinant exactly 1, so it preserves phase-space area (`symplectic_euler_preserves_area`, with all partials by `HasDerivAt`); explicit Euler inflates area by `1+h²ω²` (`explicit_euler_det`); linear Hamiltonian generators are trace-free (`hamiltonian_generator_traceless`) |
| Quantum information (`QuantumInfo.lean`) | **no-cloning theorem**: no linear map `x ↦ x⊗x` on any nonzero vector space over a characteristic-0 field (`no_cloning`, `no_qubit_cloning`); unitarity version: clonable pairs have overlap 0 or 1 (`cloning_overlap`) |
| Statistical mechanics: Ising (`Ising.lean`) | on any finite graph with any couplings: global spin flip is a symmetry at zero field (`energy_flip_zero`); **no spontaneous magnetization in finite volume** at any temperature (`no_spontaneous_magnetization`); magnetization odd and `Z` even in the field (`mag_odd`, `Z_even`); `Z > 0` |
| Condensed matter: Bloch (`Bloch.lean`) | tight-binding Hamiltonian commutes with translation (`H_comm_T`); **Bloch's theorem**: Bloch waves are translation eigenstates (`bloch_translation`) with band `E(k) = −2t cos k` (`bloch_band`); bandwidth `≤ 2\|t\|` (`band_bounded`); momentum quantization `k = 2πm/N` on a ring (`ring_quantization`) |
| Cosmology (`Cosmology.lean`) | flat FLRW universe with `P = wρ`, `a ∝ t^{2/(3(1+w))}`: Hubble rate (`power_law_hubble`), Friedmann equation (`friedmann`), continuity equation (`continuity`), acceleration equation (`acceleration`); matter and radiation decelerate (`matter_radiation_decelerate`); de Sitter has constant `H` and accelerates (`de_sitter`) |
| Numerical convergence (`Convergence.lean`) | forward Euler with `n` steps converges to the exact solution `e^{−kT}y₀` as `n → ∞` (`euler_converges`); one-step error is second order (`euler_consistent`) |
| Exact 1-D Ising chain (`IsingChain.lean`) | transfer-matrix recursion; `Z = 2(2 cosh K)ⁿ` exactly (`partition_function`); free energy per spin → `log(2 cosh K)`, analytic, so **no phase transition** (`free_energy_limit`); `⟨s₀s₁⟩ = tanh K` (`two_spin_correlation`) |
| Hydrogen atom (`Hydrogen.lean`) | for **every** `n`, `u = rⁿe^{−r/n}` (`l = n−1`) solves the radial Schrödinger equation with `Eₙ = −1/(2n²)` (`bohr_level`, derivatives by `HasDerivAt`); the 2s state has the same energy as 2p (`two_s_state`); Rydberg formula (`rydberg`) |
| Kerr black holes (`Kerr.lean`) | horizons `r± = M ± √(M²−a²)` (`horizons_are_roots`); no horizon when `a² > M²` (`overspinning_no_horizon`); horizon identity and angular velocity; ergosurface is where `g_tt = 0` and encloses the horizon (`ergosurface_gtt_zero`, `ergosphere_outside_horizon`); irreducible mass `≥ M/√2`, so ≤ 29% is extractable (`irreducible_mass`); Schwarzschild and extremal limits. Ricci-flatness of Kerr is **not** proved |
| Lax equivalence (`LaxEquivalence.lean`) | telescoping estimate `\|aⁿ−bⁿ\| ≤ nMⁿ⁻¹\|a−b\|` (`pow_sub_pow_le`); consistency + stability ⇒ global error `≤ nKh²e^{Ch(n−1)}` (`lax_bound`); forward Euler global error `≤ k²T²/n` (`euler_global_error`) |
| Standard Model anomalies (`Anomalies.lean`) | the observed hypercharges cancel `U(1)³`, gravitational, `SU(3)²U(1)`, `SU(2)²U(1)`, `SU(3)³` and Witten anomalies (`sm_anomaly_free`, `su3_cubed_and_witten`); **conversely, anomaly cancellation forces the hypercharges** given `Y(eᶜ)=1` (`hypercharges_forced`), giving charges in thirds and exactly neutral atoms (`charges`, `hadron_charges`) |
| Lorentz group (`LorentzGroup.lean`) | boosts preserve the Minkowski metric (`boost_preserves_metric`), compose by adding rapidities (`boost_add`) and form a homomorphic image of `(ℝ,+)` (`boostHom`); determinant 1; velocity composition `tanh(η+ζ)` (`velocity_composition`) |
| Gibbs variational principle (`Gibbs.lean`) | Gibbs' inequality (relative entropy ≥ 0, `gibbs_inequality`); every distribution has free energy `≥ −β⁻¹ log Z` (`variational`), attained by the Boltzmann distribution (`gibbs_minimizes`) |
| Quantum teleportation (`Teleportation.lean`) | for all four Bell outcomes, Bob's corrected state is the input state (`teleport`), each outcome with probability 1/4 (`outcome_probability`) |
| Schwarzschild geodesics (`Geodesics.lean`) | effective potential and its derivatives by `HasDerivAt` (`V_deriv`, `V1_deriv`); circular orbits (`circular_orbit`); **ISCO at r = 6M** with `V' = V'' = 0` (`isco`); ISCO energy `E² = 8/9` (`isco_energy`) |
| 3+1-D Lorentz group (`Lorentz4.lean`) | `Λᵀ η Λ = η` closed under products and inverses `η Λᵀ η` (`isLorentz_mul`, `lorentz_inverse`, `isLorentz_inv`); boosts and rotations are Lorentz (`boostX_lorentz`, `rotZ_lorentz`); invariant mass preserved (`invariant_preserved`); fixed-target `s = 2m² + 2mE` and production thresholds (`fixed_target_s`, `threshold`); antiproton production needs `E ≥ 7m` (`antiproton_threshold`) |
| Noether for rotations (`NoetherRotation.lean`) | finite rotational invariance of **any** differentiable Lagrangian implies infinitesimal invariance (`infinitesimal_invariance`), hence conservation of angular momentum along Euler–Lagrange solutions (`angular_momentum_conserved`) |
| Shannon entropy (`Shannon.lean`) | subadditivity `H(A,B) ≤ H(A) + H(B)` (mutual information ≥ 0) for any joint distribution (`subadditivity`) |
| Lattice Chern number (`LatticeChern.lean`) | Fukui–Hatsugai: for **any** link phases on an `L×L` torus the curls sum to zero (`curl_sum_zero`) and the principal-branch field strengths sum to `2π·n`, `n ∈ ℤ` (`chern_integer`) |
| Canonical commutation relations (`CCR.lean`) | no finite-dimensional matrices satisfy `AB − BA = 1` (`no_finite_ccr`); ladder operators on Fock space satisfy `[a, a†] = 1` (`ccr`), with vacuum (`vacuum`) and number eigenstates (`number_eigen`) |
| Heat-equation energy method (`HeatEnergy.lean`) | summation by parts `Σ uΔu = −Σ(∇u)²` (`sum_by_parts`); `Σ(Δu)² ≤ 4Σ(∇u)²` (`lap_sq_le`); ℓ² energy stability of FTCS for `0 ≤ r ≤ 1/2` (`energy_decay`) |
| Floating-point round-off (`RoundOff.lean`) | in the model `fl(a+b) = (a+b)(1+δ)`, `\|δ\| ≤ u`, recursive summation obeys `\|ŝₙ − Σx\| ≤ ((1+u)ⁿ − 1)Σ\|x\|` (`summation_error`) |
| Particle horizon (`Horizon.lean`) | `∫₀ᵗ t'^{−p} dt'` computed (`comoving_horizon`); `d(t) = t/(1−p)` (`particle_horizon`): `3t` in the matter era, `2t` in the radiation era (`matter_era`, `radiation_era`) — the horizon problem |
| Bell's theorem (`Bell.lean`) | CHSH `\|S\| ≤ 2` for **every** local hidden-variable model (`chsh_local`); the singlet correlation `−cos(α−β)` computed from the matrices (`singlet_correlation`); quantum value `2√2 > 2` (`chsh_quantum`, `quantum_exceeds_local`) |
| Dirac algebra (`Dirac.lean`) | the gamma matrices satisfy the Clifford algebra `{γ^μ,γ^ν} = 2η^{μν}` (`clifford`, all 16 pairs); from it alone `(Σ c_μγ^μ)² = (Σ η c²)1` (`sq_sum`), so `p̸² = p²` (`slash_sq`) and Dirac solutions lie on the mass shell (`mass_shell`) |
| Curved FLRW (`CurvedFLRW.lean`) | closed cycloid universe solves `(a')² = 2Aa − a²`, reaches `a = 2A` and recollapses at `t = 2πA` (`closed_friedmann`, `closed_max_is_max`, `big_crunch`); flat and open (`a = A(cosh η − 1)`, expanding forever) solutions (`flat_friedmann`, `open_friedmann`, `open_expands`) |
| SSH chain (`SSH.lean`) | chiral symmetry `σ_z H σ_z = −H` (`chiral`); bands `±\|h(k)\|` (`H_sq`, `normSq_h`); gap `≥ (\|v\|−\|w\|)²` (`gap_bound`); the gap closes iff `\|v\| = \|w\|` (`gap_closes_iff`) |
| Laplace–Runge–Lenz (`KeplerLRL.lean`) | along every Kepler trajectory the LRL vector is conserved (`lrl_x_conserved`, `lrl_y_conserved`), as is angular momentum (`L_conserved`) |
| Coulomb potential (`Coulomb.lean`) | `Δ(1/r) = 0` away from the origin, with second partials as iterated `deriv`s (`coulomb_harmonic`, from `second_partial`) |
| Gauge theory (`Gauge.lean`) | in **any** normed space, `F = dA` is unchanged by `A ↦ A + dχ` (`gauge_invariance`, via symmetry of second derivatives); pure gauges have `F = 0` (`pure_gauge`); Bianchi identity `dF = 0` (`bianchi`) |
| Unitary time evolution (`Stone.lean`) | in any complete normed `*`-algebra (bounded operators on any Hilbert space): `U(t) = exp(−itĤ)` is unitary (`unitary_evolution`), a one-parameter group (`U_zero`, `U_add`), solves `U' = −iĤU` (`schrodinger`) and conserves energy `U*ĤU = Ĥ` (`energy_conserved`) |
| Structure growth (`Perturbations.lean`) | matter-era growth equation `δ'' + (4/3t)δ' − (2/3t²)δ = 0`: growing mode `t^{2/3} ∝ a` and decaying mode `t^{−1}` (`growing_mode`, `decaying_mode`), and no other power laws (`power_modes`) |
| Spin representations (`Spin.lean`) | spin-½ and spin-1 matrices satisfy `[J_x, J_y] = iJ_z` cyclically (`half_xy`…`one_zx`) with Casimirs `3/4` and `2` (`half_casimir`, `one_casimir`) |
| SSH edge states (`SSHEdge.lean`) | zero modes of the semi-infinite chain are `a₀(−v/w)^m` (`zeroMode_iff`) and normalizable iff `\|v\| < \|w\|` (`edge_state_iff`): bulk–boundary correspondence |
| Full hydrogen spectrum (`HydrogenFull.lean`) | for **every** `n` and **every** `l < n`: Laguerre recursion terminates (`c_vanish`), the polynomial ODE holds (`laguerre_ode`), and `u = r^{l+1}e^{−r/n}P(r)` solves the radial equation with `Eₙ = −1/(2n²)` (`radial_equation`) |
| Noether, general (`NoetherGeneral.lean`) | on any normed configuration space, finite invariance under a one-parameter group gives infinitesimal invariance (`infinitesimal_invariance`), and the Noether charge `p(Aq)` is conserved along Euler–Lagrange solutions (`noether`) |
| Lie algebra ⇒ group (`Isometry.lean`) | in any complete normed `*`-algebra, `M*G + GM = 0` ⇒ `exp(tM)*G exp(tM) = G` (`flow_preserves_form`); hence linear Hamiltonian flows are symplectic (`linear_hamiltonian_symplectic`) |
| Coherent states (`Coherent.lean`) | `a\|α⟩ = α\|α⟩` on Fock space (`eigen_a`); Poisson weights `\|α\|^{2k}/k!` (`prob`) summing to `e^{\|α\|²}` (`norm_sq_hasSum`) |
| Liouville, nonlinear (`LiouvilleFlow.lean`) | the Hamiltonian vector field of **any** `C²` Hamiltonian on `ℝⁿ×ℝⁿ` is divergence-free (`hamiltonian_divergence_free`) |
| Dipole potential (`Multipole.lean`) | `Δ(z/r³) = 0` away from the origin (`dipole_harmonic`), the `l = 1` multipole, with transverse and axial second partials as iterated `deriv`s |
| Spin–orbit coupling (`SpinOrbit.lean`) | for commuting orbital and spin operators on any space, `J² = L² + S² + 2L·S` (`J_sq`); `L·S = ½[j(j+1) − l(l+1) − s(s+1)]` on joint eigenvectors (`LS_eigen`); `l/2` and `−(l+1)/2` for `j = l ± ½`, split by `(2l+1)/2` (`doublet_splitting`) |
| Geodesic equation (`GeodesicEq.lean`) | for **any** metric in **any** dimension, the Euler–Lagrange equations of `½ g_ij vⁱvʲ` imply `aᵃ = −Γᵃ_bc vᵇvᶜ` (`geodesic_of_EL`) |
| Colour SU(3) (`SU3.lean`) | Gell-Mann generators are traceless (`traceless`), normalized `tr(TₐTₐ) = ½` (`normalization`), obey `[T₁,T₂] = iT₃` and `[T₄,T₅] = i(T₃/2 + (√3/2)T₈)` (`comm12`, `comm45`); Casimir `C_F = 4/3` (`casimir`); Fierz identity (`fierz`) and adjoint Casimir `C_A = 3`, `Σ[Tₐ,[Tₐ,X]] = 3X` on traceless `X` (`adjoint_casimir`) |
| Multipoles of every order (`Legendre.lean`) | for **every** `l` the Legendre recursion terminates (`c_vanish`) and `P_l` solves Legendre's equation (`legendre_ode`); `∂_r(r²∂_r r^m) = m(m+1)r^m` (`radial`); interior and exterior multipoles `r^l P_l`, `r^{−(l+1)} P_l` are harmonic (`multipole_harmonic`) |
| Liouville's formula (`LiouvilleDet.lean`) | along `Φ' = A Φ`, `d/dt det Φ = tr A · det Φ` (`hasDerivAt_det`, via the multilinear derivative of `det`); a traceless variational matrix `A(t)` (e.g. `Df` of a Hamiltonian flow) preserves phase-space volume exactly (`volume_preserved`); `det Φ(t) = e^{t tr A} det Φ(0)` (`det_eq_exp`) |
| SU(3) tensor representations (`SU3Reps.lean`) | index Fierz identity `Σₐ(Tₐ)ᵢⱼ(Tₐ)ₖₗ = ½δᵢₗδⱼₖ − ⅙δᵢⱼδₖₗ` (`fierz_index`); Casimir on `3⊗3` is `7/3 + P` (`C2_apply`): sextet `10/3` (`sextet`), antitriplet `4/3` (`antitriplet`); on `3⊗3⊗3` it is `3 + P₁₂ + P₁₃ + P₂₃` (`C3_apply`): decuplet `6` (`decuplet`), and the totally antisymmetric baryon colour wavefunction is a singlet, `C = 0` (`singlet`) |
| Continuous heat and wave equations (`HeatPDE.lean`) | for any classical solution of `u_t = u_xx` on `[0,L]` with Dirichlet ends, `E = ∫u²` satisfies `E' = −2∫u_x²` (`energy_identity`, by differentiation under the integral and integration by parts) and is non-increasing (`energy_antitone`); for `u_tt = u_xx` with fixed ends the energy `½∫(u_t² + u_x²)` is conserved (`WavePDE.energy_conserved`, `energy_const`) |
| Relativistic hydrogen (`DiracHydrogen.lean`) | `G = r^γ e^{−mZαr}`, `F = −Zα/(1+γ)·G` solve the Dirac–Coulomb radial equations for `κ = −1` with `E = m√(1−(Zα)²)` (`radial_dirac`); `0 < E < m` (`bound_state`); `E ≤ m(1 − (Zα)²/2 − (Zα)⁴/8)`, i.e. rest mass, Rydberg binding, then a relativistic correction that lowers the level (`energy_bound`); every circular state `κ = −K` (`1s₁/₂, 2p₃/₂, 3d₅/₂, …`) solves the radial equations with `E = m√(1 − (Zα)²/K²)` (`radial_dirac_circular`, `EK_eq`) |
| Yukawa structure and CKM (`Yukawa.lean`) | `Q uᶜ H` is hypercharge-invariant iff `Y(H) = 1/2` (`higgs_hypercharge`), and this one doublet also makes the down-type and lepton Yukawas invariant (`yukawas_invariant`) with a neutral vacuum component (`higgs_charges`); `m = yv/√2` and the Higgs couples to fermions in proportion to their mass (`mass_and_coupling`); the standard CKM matrix `R₂₃U₁₃(δ)R₁₂` is unitary for every angle and CP phase (`V_unitary`); Kobayashi–Maskawa counting `(n−1)² = n(n−1)/2 + (n−1)(n−2)/2` (`km_count`), one CP phase for three generations (`km_values`) |
| Lax equivalence (`LaxEquivalence.lean`) | for a linear one-step scheme `S` on any normed space, the discrete Duhamel identity `u(N) − Sᴺu(0) = Σ S^{N−1−j} dⱼ` (`error_identity`); stability `‖Sⁿ‖ ≤ K` gives a global error `≤ NKδ` (`error_bound`), so stability + consistency ⇒ convergence (`convergence`); conversely, convergence for every initial datum on a Banach space ⇒ uniform stability, by Banach–Steinhaus (`stability_of_convergence`) |
| Inflationary perturbations (`Inflation.lean`) | the Bunch–Davies modes `A = cos kτ − sin kτ/(kτ)`, `B = −sin kτ − cos kτ/(kτ)` solve the de Sitter Mukhanov–Sasaki equation `v'' + (k² − 2/τ²)v = 0` (`modeA`, `modeB`, with all derivatives by `HasDerivAt`); Wronskian `−k`, i.e. canonical normalisation (`wronskian`); `k³\|v/a\|² = H²(1 + k²τ²)/2` (`power`) → `H²/2` for every `k` outside the horizon: the scale-invariant spectrum (`scale_invariant`); slow roll: modes are one profile in `kτ` (`scale_covariance`), `x^{½−ν}` is the exact superhorizon mode (`superhorizon_mode`), and `P(λk) = λ^{3−2ν}P(k)`, so `n_s − 1 = 3 − 2ν` (`spectral_tilt`) |
| Free fields as Fock algebras (`FockModes.lean`) | in any algebra with the CCR for finitely many modes, `H = Σωᵢaᵢ†aᵢ` satisfies `[H, aⱼ†] = ωⱼaⱼ†` and `[H, aⱼ] = −ωⱼaⱼ` (`comm_create`, `comm_annihilate`); on any module, `aⱼ†` raises an energy eigenvalue by `ωⱼ` and `aⱼ` lowers it (`create_raises`, `annihilate_lowers`); the vacuum has zero energy, and one- and two-particle states have energies `ωⱼ` and `ωᵢ + ωⱼ` (`vacuum_energy`, `one_particle`, `two_particle`) |
| Weyl characters (`WeylCharacter.lean`) | SU(2) Weyl character formula `sin(θ/2)·Σₖcos((n−2k)θ/2) = sin((n+1)θ/2)` (`weyl_character`), dimension `n+1` (`dimension`), `½⊗½ = 0⊕1` (`clebsch_gordan_half`); SU(3) Weyl dimension formula gives `1, 3, 3̄, 6, 8, 10` (`su3_dims`) |
| Running couplings (`RunningCoupling.lean`) | one-loop `α' = −2bα²` is solved by `α₀/(1+2bα₀t)` (`solves`), which is the unique positive solution (`unique`); asymptotic freedom `α → 0` for `b > 0` (`asymptotic_freedom`); a Landau pole for `b < 0` (`landau_pole`); dimensional transmutation: `Λ = μe^{−1/(2bα(μ))}` is scale-independent (`lambda_invariant`) |
| 2-D Chern insulator (`QWZ.lean`) | Qi–Wu–Zhang `H(k) = d(k)·σ`: `H² = \|d\|²` (`H_sq`), bands `±\|d\|` (`band_eigen`); the gap closes somewhere in the Brillouin zone iff `m ∈ {−2, 0, 2}` (`gap_closes_iff`), at the Dirac points `(0,0)`, `(0,π)`, `(π,0)`, `(π,π)` (`dirac_points`), the only places where the integer Chern number can change |
| Dirac states with a radial node (`DiracNodes.lean`) | for every `κ` (`2s₁/₂, 2p₁/₂, 3p₃/₂, …`), `G, F = r^γe^{−λr}(linear)` solve both radial Dirac–Coulomb equations at the Sommerfeld energy `E = m/√(1 + (Zα)²/(1+γ)²)` (`radial_dirac_node`, `E_sommerfeld`); the coefficient identities have explicit `linear_combination` certificates (`coeffs`; generator in `tools/dirac_node_certificates.py`); the solution is non-trivial (`A0_ne_zero`) |
| Maxwell in form language (`MaxwellForms.lean`) | Levi-Civita symbol and Hodge star `(⋆F)_{μν} = ½ε_{μνρσ}F^{ρσ}` on Minkowski space; `⋆F(E,B) = F(−B,E)`, i.e. electric–magnetic duality (`hodge_Fm`, `dual_electric`); `⋆⋆ = −1` on 2-forms (`hodge_hodge`); invariants `½F·F = B² − E²` and `¼F·⋆F = E·B` (`invariant_FF`, `invariant_FdualF`); mixed partials commute (`pd_comm`); the inhomogeneous equations `J^ν = ∂_μF^{μν}` force charge conservation `∂_νJ^ν = 0`, i.e. `d(⋆J) = dd⋆F = 0` (`charge_conservation`) |
| Determinism and flows (`FlowDependence.lean`) | for Lipschitz fields on any normed space: uniqueness of trajectories (`determinism`) and `‖x(t)−y(t)‖ ≤ ‖x(a)−y(a)‖e^{K(t−a)}` (`dependence`); for a `C²` flow `Φ(t,x)` of `ẋ = f(x)`, the variational equation `∂ₜ(D_xΦ·w) = Df(Φ)(D_xΦ·w)` (`variational`), which feeds `LiouvilleDet.volume_preserved` |
| Wigner's little groups (`Wigner.lean`) | a Lorentz transformation fixing a massive rest momentum is `diag(1, R)` with `RᵀR = 1` (`massive_little_group`), and every such rotation qualifies (`rotation_fixes`): the massive little group is `O(3)`, hence spin; for `k = (1,0,0,1)`, rotations about `z` and the null rotations `N(α,β)` are Lorentz, fix `k`, and `N(α,β)N(α',β') = N(α+α',β+β')`: the `ISO(2)` little group, hence helicity (`null_rotation_lorentz`, `null_rotation_fixes`, `null_rotation_add`, `rotZ_fixes_null`) |
| Strong subadditivity (`StrongSubadditivity.lean`) | `H(ABC) + H(B) ≤ H(AB) + H(BC)` for every tripartite distribution with positive marginals (`strong_subadditivity`), via Gibbs' inequality against `p(ab)p(bc)/p(b)` (`q_sum`); this is quantum SSA for commuting states |
| Unbounded operators (`Unbounded.lean`) | Wielandt–Wintner: in any nontrivial real normed algebra `AB − BA ≠ 1` (`no_bounded_ccr`, via `[A,Bⁿ⁺¹] = (n+1)Bⁿ`), so `[x,p] = iħ` forces unbounded operators; for partially defined symmetric operators, eigenvalues are real (`eigenvalue_real`), eigenvectors of distinct eigenvalues are orthogonal (`eigenvectors_orthogonal`), expectations are real (`expectation_real`); self-adjoint ⇒ symmetric and densely defined (`selfAdjoint_symmetric`) |
| Peierls argument, quantitative core (`Peierls.lean`) | non-backtracking walks with `n+1` steps on ℤ² number exactly `4·3ⁿ` (`walks_card`, via an explicit equivalence `extend`); the contour sum `Σ L(3e^{−2β})ᴸ ≤ 4/9` once `e^{−2β} ≤ 1/12` (`peierls_sum`), i.e. for `β ≥ ln12/2` (`threshold`); given the geometric contour estimate, `P(σ₀ = −) < ½` uniformly in volume (`peierls`) |
| CMB acoustic peaks and Sachs–Wolfe (`CMB.lean`) | the tight-coupling oscillator `Θ'' + ω²Θ = −ω²Ψ` is solved by `(Θ₀+Ψ)cos ωη − Ψ` (`acoustic_solution`), uniquely, by energy conservation (`acoustic_unique`); `Θ+Ψ` is extremal at last scattering iff `ks = nπ` (`peak_condition`), so the peaks are harmonic `1:2:3` (`peak_ratios`); `ΔT/T = Ψ/3` for adiabatic modes (`sachs_wolfe`) |
| Focusing theorem (`Focusing.lean`) | Raychaudhuri's equation with σ² ≥ 0, ω = 0 and the null/strong energy condition gives `θ' ≤ −θ²/c` (`raychaudhuri_bound`); then `1/θ` grows at least linearly (`inv_growth`), so a congruence with `θ(0) < 0` cannot stay regular past affine parameter `c/(−θ(0))` (`focusing`) — the analytic core of the Penrose–Hawking singularity theorems |
| Floating-point rounding (`FloatRound.lean`) | in a `p`-bit binary format, round-to-nearest errs by at most half an ulp (`rnd_error`), hence by at most `u = 2^(-p)` relatively (`rnd_relative`), which derives the standard model `fl(x) = x(1+δ)`, `\|δ\| ≤ u` (`standard_model`) instead of assuming it; rounded values are representable (`rnd_repr`); Sterbenz's lemma: `x − y` is exact when `y/2 ≤ x ≤ 2y` (`sterbenz`) |
| SSH winding number (`Winding.lean`) | the bulk invariant `W = (1/2πi)∫₀^{2π} h'/h dk` of `h(k) = v + w e^{ik}` is computed as a Cauchy integral (`integral_eq_circle`): `W = 1` for `\|v\| < \|w\|` (`winding_topological`), `W = 0` for `\|v\| > \|w\|` (`winding_trivial`), so it is quantized off the transition (`winding_quantized`) |
| QWZ Chern numbers (`QWZChern.lean`) | the Chern number as the degree of `d̂ : T² → S²` counted at the north pole: `d_x = d_y = 0` exactly on `{0,π}²` (`zeros_iff`), all preimages regular (`jacobian`, `jac_regular`); `C = −1` for `0<m<2`, `+1` for `−2<m<0`, `0` for `\|m\|>2` (`chern_topological_pos`, `chern_topological_neg`, `chern_trivial`); the south-pole count agrees (`north_eq_south`) |
| Dirac–Coulomb states with two radial nodes (`DiracNodes2.lean`) | for every `κ`, with `N = 2 + γ`, explicit quadratic-polynomial spinors `r^γ e^{−λr}(A₀+A₁r+A₂r²)` solve both radial Dirac equations at the Sommerfeld energy `E = mN/√(N²+a²)` (`radial_dirac_node2`, `E_sommerfeld`); eight coefficient identities checked by `ring` and `linear_combination` certificates (`coeffs2`, generator `tools/dirac_node2_certificates.py`); non-trivial for `0 < a² < 1 ≤ κ²` (`A0_ne_zero`) |
| CMB baryon loading and Silk damping (`CMBBaryon.lean`) | with baryon ratio `R` the acoustic solution and its uniqueness carry over (`baryon_solution`, `baryon_unique`); the extrema are `(−1)ⁿA − RΨ` (`baryon_peaks`, `peak_sum`), so compression peaks beat rarefaction peaks in a well (`odd_even_asymmetry`) and the sound speed drops (`sound_speed`); the diffusion-damped oscillator `e^{−Γη}(cos Ωη + (Γ/Ω) sin Ωη)` (`damped_solution`) obeys the envelope bound (`damped_envelope`), which falls strictly with `k` for `Γ = dk²` (`silk_suppression`) |
| Slow-roll observables (`SlowRoll.lean`) | `n_s − 1 = 2η − 6ε` from `ν = 3/2 + 3ε − η` (`tilt_from_potential`); for `m²φ²/2`: `ε = η = 2/φ²`, `N = φ²/4`, `n_s − 1 = −2/N`, `r = 8/N` (`quadratic`); for `λφ⁴/4`: `n_s − 1 = −3/N`, `r = 16/N` (`quartic`) |
| Gauge–Yukawa running (`RGTwo.lean`) | for `g' = −bg³`, `y' = y(ay² − cg²)` the ratio `ρ = y²/g²` obeys `ρ' = 2g²ρ(aρ − c + b)` (`ratio_flow`); the Pendleton–Ross line `y = √ρ* g`, `ρ* = (c−b)/a`, is an exact solution (`fixed_ratio`) and attracts towards the infrared (`deviation_flow`, `ir_attractive`) |
| Half-integer Hankel modes (`HankelModes.lean`) | for every `n`, `w = e^{−ix} Σ_{j≤n} c_j x^{−j}` with `c_{j+1} = i(j(j+1) − n(n+1))c_j/(2(j+1))` solves `w'' + (1 − n(n+1)/x²)w = 0`, i.e. the mode equation with `ν = n + 1/2` (`mode_equation`, via the telescoping `key_sum`); the series terminates (`c_succ_n`); `ν = 1/2` and `ν = 3/2` give `e^{−ix}` and `e^{−ix}(1 − i/x)` (`mode_half`, `mode_three_halves`) |
| Action–angle variables (`ActionAngle.lean`) | `q = √(2I/ω) sin θ`, `p = √(2Iω) cos θ` is canonical, Jacobian `1` (`canonical`); `H = ωI` (`hamiltonian`); the flow is `θ₀ + ωt` at fixed `I` (`linear_flow`) with period `2π/ω` (`period`); the actions of uncoupled oscillators are in involution (`actions_involution`, `action_partials`): the invariant tori of the Arnold–Liouville picture |
| Infinite-mode Fock space (`FockSpace.lean`) | amplitudes on occupation configurations `ℕ →₀ ℕ` of countably many modes, with `(a_kψ)(n) = √(n_k+1) ψ(n+e_k)` and `(a_k†ψ)(n) = √n_k ψ(n−e_k)`: `[a_j, a_k†] = δ_jk` (`ccr`), `[a_j, a_k] = 0` (`ann_comm`), `a_kΩ = 0` (`vacuum_annihilated`), `a_k†a_k = n_k` (`number`), and `a_k†` is the `ℓ²`-adjoint of `a_k` (`adjoint`) |
| Poincaré representation (`Poincare.lean`) | `(U(a,Λ)ψ)(p) = e^{i⟨p,a⟩}ψ(Λ⁻¹p)` obeys the Poincaré group law `U(a₁,Λ₁)U(a₂,Λ₂) = U(a₁+Λ₁a₂, Λ₁Λ₂)` (`rep_mul`, `pair_move`, `linv_mul`), `U(0,1) = id` (`rep_one`), commuting translations (`translations`), pointwise unitarity (`pointwise_unitary`), and preserves each mass shell (`mass_shell`, `mass_shell_support`) |
| Weak Dirichlet problem (`WeakDirichlet.lean`) | for continuous `f`, `u = Cx − ∫₀ˣ(x−y)f` satisfies `u(0) = u(1) = 0`, `u'' = −f` (`u_zero`, `u_one`, `u_strong`) and the weak formulation `∫u'v' = ∫fv` for every `C¹` test function (`weak_solution`); the energy argument `∫w'² = 0 ⇒ w = 0` (`energy_unique`) makes `C¹` weak solutions unique (`weak_unique`) |
| Maxwell on curved spacetime (`MaxwellCurved.lean`) | the field-strength density `𝔉^{μν} = √−g g^{μα}g^{νβ}F_{αβ}` is antisymmetric and `C²` for any `C²` metric (`density_antisymm`, `density_smooth`), so the current defined by `∂_μ𝔉^{μν} = √−g J^ν` has vanishing covariant divergence (`curved_charge_conservation`, `covariant_divergence`); the flat limit is recovered (`flat_limit`) |
| Stone's converse, bounded case (`StoneConverse.lean`) | in any complete normed `*`-algebra, a unitary group `V(s+t) = V(s)V(t)` differentiable at `0` satisfies `V' = VB` everywhere (`deriv_everywhere`), `B` commutes with `V` (`commutes`), `B* = −B` (`generator_skew`), `H = iB` is self-adjoint (`generator_selfAdjoint`) and `V(t) = exp(−itH)` (`stone_converse`) |
| Differentiable dependence on initial data (`SmoothDependence.lean`) | for `ẋ = f(x)` with `\|f'\| ≤ L` and `f'` `K`-Lipschitz: the Taylor bound (`taylor_bound`); `\|y(t) − x(t) − hY(t)\| ≤ h²·G(t)` with `Y` the variational solution (`first_order`, by Grönwall); hence the flow is differentiable in the initial point with derivative `Y(t)` (`flow_differentiable`) |
| Two-loop running (`RGTwoLoop.lean`) | for `β(g) = −g³(b₀ + b₁g²)`, `T(g) = 1/(2b₀g²) + (b₁/b₀²) log g − (b₁/2b₀²) log(b₀ + b₁g²)` has `T' = 1/β` (`invariant`), so `T(g(t)) − t` is constant along every solution, the two-loop `Λ` parameter (`two_loop_lambda`); one-loop limit (`one_loop_limit`); the coupling still decreases (`decreasing`) |
| Tsirelson's bound (`Tsirelson.lean`) | for ±1 observables on any Hilbert space, `\|⟨CHSH⟩\| ≤ 2√2` (`tsirelson`); self-adjoint involutions are isometries (`norm_involution`) |
| Free scalar field | a Klein–Gordon plane wave is a solution iff it is on the mass shell `ω²=k²+m²` (`klein_gordon_plane_wave`, `plane_wave_dtt`) |
| Nonlinear PDE | Cole–Hopf: `u = −2νφ_x/φ` solves viscous Burgers `u_t+uu_x=νu_xx` whenever `φ` solves the heat equation (`cole_hopf`, pointwise algebraic form) |
| Category / simulation | `comp_assoc`, `id_comp`, `comp_id`, `run_comp`, `connectable_trans`; the array-based runner equals the mathematical iterate (`Grid.run_eq_iterate`) |

## Verified simulation

`Simulate.lean` runs the same `eulerStep`, `symplecticStep` and `heatStep` the theorems are about. They are generic over `[Add][Sub][Mul]`, so they run over `Float` and `ℚ`. The output below is from `lake env lean FormalPhys/Simulate.lean`:

| Experiment | Result | Proved prediction |
|---|---|---|
| Explicit Euler, ω=1, h=0.1, 1000 steps, E₀=1 | E = 20959.155638 | `(1+h²)^1000 = 1.01^1000 = 20959.16` |
| Symplectic Euler, same parameters | final E = 1.042642; min/max over the trajectory 0.952381 / 1.052631 | bound `Ẽ₀/(1−hω/2) = 1/0.95 = 1.0526316` |
| Symplectic Euler over ℚ, 200 steps | modified energy is exactly invariant: `true` | `symplectic_invariant_iter` |
| Heat FTCS, r=0.4, 500 steps | min 0.031223, max 0.031277, total 1.000000 | max principle + conservation |
| Heat FTCS, r=0.6, 500 steps | values grow to about ±3.6·10⁷¹ | `heat_unstable` (r > 1/2) |
| 20 successive 0.9c boosts, over ℚ | w < 1, with 1 − w ≈ 2⁻⁸³ | `velocity_addition_subluminal` |
| Lorentz boost β=3/5 of event (t,x)=(7,2), over ℚ | interval 45 → 45 | `lorentz_interval` |
| Circular orbits r = 1, 4, 9, 25 (GM=1), over ℚ | (T/2π)²/r³ = 1, 1, 1, 1 | `kepler_third_law` |
| Taylor–Green vortex, ν=0.1, 3 sample points (Float) | x-momentum residual 0.000000 at each point (round-off only) | `tg_momentum_x` |
| Forward Euler for y'=−y on [0,1], n = 10, 100, 1000, 10000 steps | error 0.019201, 0.001847, 0.000184, 0.000018 (first order; within the proved bound 1/n) | `euler_converges`, `euler_global_error` |
| Hydrogen Lyman-α and Balmer-α from `Eₙ = −1/(2n²)` | 121.50 nm and 656.11 nm (observed 121.6, 656.3; the gap is the unmodelled reduced-mass correction) | `bohr_level`, `rydberg` |

## Verification status

- `lake build`: all modules build.
- No `sorry`, `admit`, `axiom` or `native_decide` in the source. The two `#check_failure` lines are expected to fail: they demonstrate dimension errors.
- `lake env lean FormalPhys/Audit.lean` reports: `audited 1148 FormalPhys theorems; non-standard axioms: 0`.
  - The count includes generated `ext`/`simp` lemmas.
  - Only `propext`, `Classical.choice` and `Quot.sound` are used.
- `lean4checker` re-checks each of the 97 modules in a fresh kernel: all exit 0. A nonexistent module exits 1, so the check is not vacuous.

Build (Lean 4.12.0, Mathlib v4.12.0):

```
cd formalphys
lake exe cache get && lake build
lake env lean FormalPhys/Audit.lean      # axiom audit
lake env lean FormalPhys/Simulate.lean   # run the simulations
```

## Scope (honest statement)

The goal says "a comprehensive simulation of all physical phenomena". That is not a finite task, and this library doesn't claim it.

What FormalPhys provides:

- a sound, extensible architecture: dimension-typed quantities, a category of admissible laws, certified composites, automatic axiom audit, and verified runners;
- proved, executable instances across classical mechanics, numerical integration, diffusion, waves, beams, circuits, equilibrium thermodynamics, special relativity, basic quantum mechanics, nonlinear population dynamics, electromagnetism, Schwarzschild gravity, statistical mechanics and optics.

Out of scope:

- quantum mechanics and relativity beyond the basic results above (bounded algebraic operator theory on arbitrary Hilbert spaces, but no unbounded operators, spectral theorem for them, or Stone's theorem; 4-D vacuum Einstein equations verified for Schwarzschild at a point from its 2-jet, but no general tensor calculus on manifolds, no Kerr or cosmological metrics, no singularity theorems; free fields only, no interacting or quantized QFT);
- turbulence and general nonlinear PDEs (covered: nonlinear ODEs and the exactly linearisable viscous Burgers equation; no existence/regularity theory, e.g. Navier–Stokes; only exact classical solutions are verified);
- general error and convergence theorems for discretisations (beyond the stability results above);
- floating-point round-off. Theorems are over ℝ (and ℚ); the `Float` runs are evidence, not proofs about IEEE arithmetic.

To add a domain:

1. Define its state as an `Obj` with a validity predicate.
2. Write its update as a `Law` with a preservation proof, using generic `[Add][Sub][Mul]` step functions.
3. Prove the conservation, stability or exact-solution theorem over ℝ.
4. Add a `#eval` to `Simulate.lean`.

`Audit.lean` picks up the new theorems automatically.
