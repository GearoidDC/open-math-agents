import E889HighPanelB23087E7

/-! Kernel verification of adjacent on the packed character panel. -/
namespace Erdos889.HighPanel.B23087E7
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem adjacentAt0 : Span (adjacent panel) 0 96 :=
  span_finite (width:=96) (by decide +kernel)

private theorem adjacentAt96 : Span (adjacent panel) 96 192 :=
  span_finite (width:=96) (by decide +kernel)

private theorem adjacentAt192 : Span (adjacent panel) 192 288 :=
  span_finite (width:=96) (by decide +kernel)

private theorem adjacentAt288 : Span (adjacent panel) 288 384 :=
  span_finite (width:=96) (by decide +kernel)

private theorem adjacentAt384 : Span (adjacent panel) 384 480 :=
  span_finite (width:=96) (by decide +kernel)

private theorem adjacentAt480 : Span (adjacent panel) 480 576 :=
  span_finite (width:=96) (by decide +kernel)

private theorem adjacentAt576 : Span (adjacent panel) 576 672 :=
  span_finite (width:=96) (by decide +kernel)

private theorem adjacentAt672 : Span (adjacent panel) 672 768 :=
  span_finite (width:=96) (by decide +kernel)

private theorem adjacentAt768 : Span (adjacent panel) 768 864 :=
  span_finite (width:=96) (by decide +kernel)

private theorem adjacentAt864 : Span (adjacent panel) 864 960 :=
  span_finite (width:=96) (by decide +kernel)

private theorem adjacentAt960 : Span (adjacent panel) 960 1056 :=
  span_finite (width:=96) (by decide +kernel)

private theorem adjacentAt1056 : Span (adjacent panel) 1056 1152 :=
  span_finite (width:=96) (by decide +kernel)

private theorem adjacentAt1152 : Span (adjacent panel) 1152 1248 :=
  span_finite (width:=96) (by decide +kernel)

private theorem adjacentAt1248 : Span (adjacent panel) 1248 1344 :=
  span_finite (width:=96) (by decide +kernel)

private theorem adjacentAt1344 : Span (adjacent panel) 1344 1440 :=
  span_finite (width:=96) (by decide +kernel)

private theorem adjacentAt1440 : Span (adjacent panel) 1440 1536 :=
  span_finite (width:=96) (by decide +kernel)

private theorem adjacentAt1536 : Span (adjacent panel) 1536 1632 :=
  span_finite (width:=96) (by decide +kernel)

private theorem adjacentAt1632 : Span (adjacent panel) 1632 1728 :=
  span_finite (width:=96) (by decide +kernel)

private theorem adjacentAt1728 : Span (adjacent panel) 1728 1824 :=
  span_finite (width:=96) (by decide +kernel)

private theorem adjacentAt1824 : Span (adjacent panel) 1824 1920 :=
  span_finite (width:=96) (by decide +kernel)

private theorem adjacentAt1920 : Span (adjacent panel) 1920 2016 :=
  span_finite (width:=96) (by decide +kernel)

private theorem adjacentAt2016 : Span (adjacent panel) 2016 2112 :=
  span_finite (width:=96) (by decide +kernel)

private theorem adjacentAt2112 : Span (adjacent panel) 2112 2208 :=
  span_finite (width:=96) (by decide +kernel)

private theorem adjacentAt2208 : Span (adjacent panel) 2208 2304 :=
  span_finite (width:=96) (by decide +kernel)

private theorem adjacentAt2304 : Span (adjacent panel) 2304 2400 :=
  span_finite (width:=96) (by decide +kernel)

private theorem adjacentAt2400 : Span (adjacent panel) 2400 2496 :=
  span_finite (width:=96) (by decide +kernel)

private theorem adjacentAt2496 : Span (adjacent panel) 2496 2592 :=
  span_finite (width:=96) (by decide +kernel)

private theorem adjacentAt2592 : Span (adjacent panel) 2592 2688 :=
  span_finite (width:=96) (by decide +kernel)

private theorem adjacentAt2688 : Span (adjacent panel) 2688 2784 :=
  span_finite (width:=96) (by decide +kernel)

private theorem adjacentAt2784 : Span (adjacent panel) 2784 2880 :=
  span_finite (width:=96) (by decide +kernel)

private theorem adjacentAt2880 : Span (adjacent panel) 2880 2906 :=
  span_finite (width:=26) (by decide +kernel)

theorem sorted_checked : Span (adjacent panel) 0 2906 :=
  (span_join (span_join (span_join (span_join (span_join adjacentAt0 adjacentAt96) (span_join adjacentAt192 adjacentAt288)) (span_join (span_join adjacentAt384 adjacentAt480) (span_join adjacentAt576 adjacentAt672))) (span_join (span_join (span_join adjacentAt768 adjacentAt864) (span_join adjacentAt960 adjacentAt1056)) (span_join (span_join adjacentAt1152 adjacentAt1248) (span_join adjacentAt1344 adjacentAt1440)))) (span_join (span_join (span_join (span_join adjacentAt1536 adjacentAt1632) (span_join adjacentAt1728 adjacentAt1824)) (span_join (span_join adjacentAt1920 adjacentAt2016) (span_join adjacentAt2112 adjacentAt2208))) (span_join (span_join (span_join adjacentAt2304 adjacentAt2400) (span_join adjacentAt2496 adjacentAt2592)) (span_join (span_join adjacentAt2688 adjacentAt2784) adjacentAt2880))))
end Erdos889.HighPanel.B23087E7
#print axioms Erdos889.HighPanel.B23087E7.sorted_checked
