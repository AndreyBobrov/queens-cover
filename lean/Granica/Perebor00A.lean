import Granica.Hod00

/-! # Перебор вида 00 для k от 587 до 604, выполняет ядро Lean -/

namespace Granica

set_option maxRecDepth 100000 in
theorem perebor00A : (List.range 18).all (fun i => prov00k (587 + i)) = true := by
  decide +kernel

end Granica
