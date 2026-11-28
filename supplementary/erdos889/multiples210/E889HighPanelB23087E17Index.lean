import E889HighPanelB23087E17Inputs

/-! The sorted dictionary, erasure keys and fixed-column checks. -/
namespace Erdos889.HighPanel.B23087E17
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

private theorem adjacentAt2880 : Span (adjacent panel) 2880 2976 :=
  span_finite (width:=96) (by decide +kernel)

private theorem adjacentAt2976 : Span (adjacent panel) 2976 3072 :=
  span_finite (width:=96) (by decide +kernel)

private theorem adjacentAt3072 : Span (adjacent panel) 3072 3168 :=
  span_finite (width:=96) (by decide +kernel)

private theorem adjacentAt3168 : Span (adjacent panel) 3168 3264 :=
  span_finite (width:=96) (by decide +kernel)

private theorem adjacentAt3264 : Span (adjacent panel) 3264 3341 :=
  span_finite (width:=77) (by decide +kernel)

theorem sorted_checked : Span (adjacent panel) 0 3341 :=
  (span_join (span_join (span_join (span_join (span_join (span_join adjacentAt0 adjacentAt96) (span_join adjacentAt192 adjacentAt288)) (span_join (span_join adjacentAt384 adjacentAt480) (span_join adjacentAt576 adjacentAt672))) (span_join (span_join (span_join adjacentAt768 adjacentAt864) (span_join adjacentAt960 adjacentAt1056)) (span_join (span_join adjacentAt1152 adjacentAt1248) (span_join adjacentAt1344 adjacentAt1440)))) (span_join (span_join (span_join (span_join adjacentAt1536 adjacentAt1632) (span_join adjacentAt1728 adjacentAt1824)) (span_join (span_join adjacentAt1920 adjacentAt2016) (span_join adjacentAt2112 adjacentAt2208))) (span_join (span_join (span_join adjacentAt2304 adjacentAt2400) (span_join adjacentAt2496 adjacentAt2592)) (span_join (span_join adjacentAt2688 adjacentAt2784) (span_join adjacentAt2880 adjacentAt2976))))) (span_join (span_join adjacentAt3072 adjacentAt3168) adjacentAt3264))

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

private theorem extraOKAt416 : Span (extraOK panel) 416 448 :=
  span_finite (width:=32) (by decide +kernel)

private theorem extraOKAt448 : Span (extraOK panel) 448 480 :=
  span_finite (width:=32) (by decide +kernel)

private theorem extraOKAt480 : Span (extraOK panel) 480 512 :=
  span_finite (width:=32) (by decide +kernel)

private theorem extraOKAt512 : Span (extraOK panel) 512 544 :=
  span_finite (width:=32) (by decide +kernel)

private theorem extraOKAt544 : Span (extraOK panel) 544 576 :=
  span_finite (width:=32) (by decide +kernel)

private theorem extraOKAt576 : Span (extraOK panel) 576 608 :=
  span_finite (width:=32) (by decide +kernel)

private theorem extraOKAt608 : Span (extraOK panel) 608 640 :=
  span_finite (width:=32) (by decide +kernel)

private theorem extraOKAt640 : Span (extraOK panel) 640 672 :=
  span_finite (width:=32) (by decide +kernel)

private theorem extraOKAt672 : Span (extraOK panel) 672 704 :=
  span_finite (width:=32) (by decide +kernel)

private theorem extraOKAt704 : Span (extraOK panel) 704 736 :=
  span_finite (width:=32) (by decide +kernel)

private theorem extraOKAt736 : Span (extraOK panel) 736 768 :=
  span_finite (width:=32) (by decide +kernel)

private theorem extraOKAt768 : Span (extraOK panel) 768 800 :=
  span_finite (width:=32) (by decide +kernel)

private theorem extraOKAt800 : Span (extraOK panel) 800 832 :=
  span_finite (width:=32) (by decide +kernel)

private theorem extraOKAt832 : Span (extraOK panel) 832 846 :=
  span_finite (width:=14) (by decide +kernel)

theorem erasure_checked : Span (extraOK panel) 0 846 :=
  (span_join (span_join (span_join (span_join (span_join extraOKAt0 extraOKAt32) (span_join extraOKAt64 extraOKAt96)) (span_join (span_join extraOKAt128 extraOKAt160) (span_join extraOKAt192 extraOKAt224))) (span_join (span_join (span_join extraOKAt256 extraOKAt288) (span_join extraOKAt320 extraOKAt352)) (span_join (span_join extraOKAt384 extraOKAt416) (span_join extraOKAt448 extraOKAt480)))) (span_join (span_join (span_join (span_join extraOKAt512 extraOKAt544) (span_join extraOKAt576 extraOKAt608)) (span_join (span_join extraOKAt640 extraOKAt672) (span_join extraOKAt704 extraOKAt736))) (span_join (span_join extraOKAt768 extraOKAt800) extraOKAt832)))

private theorem fixedColumnAt0 : Span fixedColumn 0 12 :=
  span_finite (width:=12) (by decide +kernel)

private theorem fixedColumnAt12 : Span fixedColumn 12 24 :=
  span_finite (width:=12) (by decide +kernel)

private theorem fixedColumnAt24 : Span fixedColumn 24 36 :=
  span_finite (width:=12) (by decide +kernel)

theorem fixed_checked : Span fixedColumn 0 36 :=
  (span_join (span_join fixedColumnAt0 fixedColumnAt12) fixedColumnAt24)

end Erdos889.HighPanel.B23087E17
#print axioms Erdos889.HighPanel.B23087E17.sorted_checked
#print axioms Erdos889.HighPanel.B23087E17.erasure_checked
#print axioms Erdos889.HighPanel.B23087E17.fixed_checked
