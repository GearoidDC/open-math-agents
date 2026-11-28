import E889HighPanelB23087E7

/-! Kernel verification of extraOK on the packed character panel. -/
namespace Erdos889.HighPanel.B23087E7
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem extraOKAt0 : Span (extraOK panel) 0 32 :=
  span_finite (width:=32) (by decide +kernel)

private theorem extraOKAt32 : Span (extraOK panel) 32 64 :=
  span_finite (width:=32) (by decide +kernel)

private theorem extraOKAt64 : Span (extraOK panel) 64 96 :=
  span_finite (width:=32) (by decide +kernel)

private theorem extraOKAt96 : Span (extraOK panel) 96 128 :=
  span_finite (width:=32) (by decide +kernel)

private theorem extraOKAt128 : Span (extraOK panel) 128 160 :=
  span_finite (width:=32) (by decide +kernel)

private theorem extraOKAt160 : Span (extraOK panel) 160 192 :=
  span_finite (width:=32) (by decide +kernel)

private theorem extraOKAt192 : Span (extraOK panel) 192 224 :=
  span_finite (width:=32) (by decide +kernel)

private theorem extraOKAt224 : Span (extraOK panel) 224 256 :=
  span_finite (width:=32) (by decide +kernel)

private theorem extraOKAt256 : Span (extraOK panel) 256 288 :=
  span_finite (width:=32) (by decide +kernel)

private theorem extraOKAt288 : Span (extraOK panel) 288 320 :=
  span_finite (width:=32) (by decide +kernel)

private theorem extraOKAt320 : Span (extraOK panel) 320 352 :=
  span_finite (width:=32) (by decide +kernel)

private theorem extraOKAt352 : Span (extraOK panel) 352 384 :=
  span_finite (width:=32) (by decide +kernel)

private theorem extraOKAt384 : Span (extraOK panel) 384 416 :=
  span_finite (width:=32) (by decide +kernel)

theorem erasure_checked : Span (extraOK panel) 0 416 :=
  (span_join (span_join (span_join (span_join extraOKAt0 extraOKAt32) (span_join extraOKAt64 extraOKAt96)) (span_join (span_join extraOKAt128 extraOKAt160) (span_join extraOKAt192 extraOKAt224))) (span_join (span_join (span_join extraOKAt256 extraOKAt288) (span_join extraOKAt320 extraOKAt352)) extraOKAt384))
end Erdos889.HighPanel.B23087E7
#print axioms Erdos889.HighPanel.B23087E7.erasure_checked
