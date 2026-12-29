import Granica.Hod00

/-! # Перебор вида 00 для k от 605 до 622, выполняет ядро Lean -/

namespace Granica

set_option maxRecDepth 100000 in
theorem perebor00B : (List.range 18).all (fun i => prov00k (605 + i)) = true := by
  decide +kernel

end Granica
