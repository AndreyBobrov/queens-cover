import Granica.Hod00

/-! # Перебор вида 00 для k от 623 до 639, выполняет ядро Lean -/

namespace Granica

set_option maxRecDepth 100000 in
theorem perebor00V : (List.range 17).all (fun i => prov00k (623 + i)) = true := by
  decide +kernel

end Granica
