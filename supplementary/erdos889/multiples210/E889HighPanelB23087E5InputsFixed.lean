import E889HighPanelB23087E5Inputs

/-! Kernel verification of fixedColumn on the packed character panel. -/
namespace Erdos889.HighPanel.B23087E5
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem fixedColumnAt0 : Span fixedColumn 0 12 :=
  span_finite (width:=12) (by decide +kernel)

private theorem fixedColumnAt12 : Span fixedColumn 12 24 :=
  span_finite (width:=12) (by decide +kernel)

private theorem fixedColumnAt24 : Span fixedColumn 24 36 :=
  span_finite (width:=12) (by decide +kernel)

theorem fixed_checked : Span fixedColumn 0 36 :=
  (span_join (span_join fixedColumnAt0 fixedColumnAt12) fixedColumnAt24)
end Erdos889.HighPanel.B23087E5
#print axioms Erdos889.HighPanel.B23087E5.fixed_checked
