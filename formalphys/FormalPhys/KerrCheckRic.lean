import FormalPhys.KerrFormulas

/-! Kernel checks of the Ricci components of Kerr, split by index. -/

noncomputable section

namespace FormalPhys.KerrRicci

open PolyCheck KerrRF KerrTables

set_option maxRecDepth 100000 in
theorem ric00 : isZ (ricF 0 0) = true := by rfl
set_option maxRecDepth 100000 in
theorem ric01 : isZ (ricF 0 1) = true := by rfl
set_option maxRecDepth 100000 in
theorem ric02 : isZ (ricF 0 2) = true := by rfl
set_option maxRecDepth 100000 in
theorem ric03 : isZ (ricF 0 3) = true := by rfl
set_option maxRecDepth 100000 in
theorem ric10 : isZ (ricF 1 0) = true := by rfl
set_option maxRecDepth 100000 in
theorem ric11 : isZ (ricF 1 1) = true := by rfl
set_option maxRecDepth 100000 in
theorem ric12 : isZ (ricF 1 2) = true := by rfl
set_option maxRecDepth 100000 in
theorem ric13 : isZ (ricF 1 3) = true := by rfl
set_option maxRecDepth 100000 in
theorem ric20 : isZ (ricF 2 0) = true := by rfl
set_option maxRecDepth 100000 in
theorem ric21 : isZ (ricF 2 1) = true := by rfl
set_option maxRecDepth 100000 in
theorem ric22 : isZ (ricF 2 2) = true := by rfl
set_option maxRecDepth 100000 in
theorem ric23 : isZ (ricF 2 3) = true := by rfl
set_option maxRecDepth 100000 in
theorem ric30 : isZ (ricF 3 0) = true := by rfl
set_option maxRecDepth 100000 in
theorem ric31 : isZ (ricF 3 1) = true := by rfl
set_option maxRecDepth 100000 in
theorem ric32 : isZ (ricF 3 2) = true := by rfl
set_option maxRecDepth 100000 in
theorem ric33 : isZ (ricF 3 3) = true := by rfl

theorem ric_ok (b d : Fin 4) : isZ (ricF b d) = true := by
  fin_cases b <;> fin_cases d
  exacts [ric00, ric01, ric02, ric03, ric10, ric11, ric12, ric13, ric20, ric21, ric22, ric23,
    ric30, ric31, ric32, ric33]

end FormalPhys.KerrRicci
