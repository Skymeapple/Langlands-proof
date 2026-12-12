import FormalPhys.KerrFormulas

/-! Kernel checks of the derivative of the Christoffel symbols (Kerr), split by index. -/

noncomputable section

namespace FormalPhys.KerrRicci

open PolyCheck KerrRF KerrTables

set_option maxRecDepth 100000 in
theorem chkdΓ00 : chkdΓ 0 0 = true := by rfl
set_option maxRecDepth 100000 in
theorem chkdΓ01 : chkdΓ 0 1 = true := by rfl
set_option maxRecDepth 100000 in
theorem chkdΓ02 : chkdΓ 0 2 = true := by rfl
set_option maxRecDepth 100000 in
theorem chkdΓ03 : chkdΓ 0 3 = true := by rfl
set_option maxRecDepth 100000 in
theorem chkdΓ10 : chkdΓ 1 0 = true := by rfl
set_option maxRecDepth 100000 in
theorem chkdΓ11 : chkdΓ 1 1 = true := by rfl
set_option maxRecDepth 100000 in
theorem chkdΓ12 : chkdΓ 1 2 = true := by rfl
set_option maxRecDepth 100000 in
theorem chkdΓ13 : chkdΓ 1 3 = true := by rfl
set_option maxRecDepth 100000 in
theorem chkdΓ20 : chkdΓ 2 0 = true := by rfl
set_option maxRecDepth 100000 in
theorem chkdΓ21 : chkdΓ 2 1 = true := by rfl
set_option maxRecDepth 100000 in
theorem chkdΓ22 : chkdΓ 2 2 = true := by rfl
set_option maxRecDepth 100000 in
theorem chkdΓ23 : chkdΓ 2 3 = true := by rfl
set_option maxRecDepth 100000 in
theorem chkdΓ30 : chkdΓ 3 0 = true := by rfl
set_option maxRecDepth 100000 in
theorem chkdΓ31 : chkdΓ 3 1 = true := by rfl
set_option maxRecDepth 100000 in
theorem chkdΓ32 : chkdΓ 3 2 = true := by rfl
set_option maxRecDepth 100000 in
theorem chkdΓ33 : chkdΓ 3 3 = true := by rfl

theorem chkdΓ_ok (k a : Fin 4) : chkdΓ k a = true := by
  fin_cases k <;> fin_cases a
  exacts [chkdΓ00, chkdΓ01, chkdΓ02, chkdΓ03, chkdΓ10, chkdΓ11, chkdΓ12, chkdΓ13, chkdΓ20, chkdΓ21, chkdΓ22, chkdΓ23, chkdΓ30, chkdΓ31, chkdΓ32, chkdΓ33]

theorem dΓ_spec (k i j l : Fin 4) : isZ (sub (dΓF k i j l) (dΓT k i j l)) = true :=
  all_spec (all_spec (chkdΓ_ok k i) j) l

end FormalPhys.KerrRicci
