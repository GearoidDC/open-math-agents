import E889HighPanelB23087E5Inputs

/-! Kernel verification of rowIsGood on the packed character panel. -/
namespace Erdos889.HighPanel.B23087E5
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem rowIsGoodAt0 : Span rowIsGood 0 2 :=
  span_finite (width:=2) (by decide +kernel)

private theorem rowIsGoodAt2 : Span rowIsGood 2 4 :=
  span_finite (width:=2) (by decide +kernel)

private theorem rowIsGoodAt4 : Span rowIsGood 4 6 :=
  span_finite (width:=2) (by decide +kernel)

private theorem rowIsGoodAt6 : Span rowIsGood 6 8 :=
  span_finite (width:=2) (by decide +kernel)

private theorem rowIsGoodAt8 : Span rowIsGood 8 10 :=
  span_finite (width:=2) (by decide +kernel)

private theorem rowIsGoodAt10 : Span rowIsGood 10 12 :=
  span_finite (width:=2) (by decide +kernel)

private theorem rowIsGoodAt12 : Span rowIsGood 12 14 :=
  span_finite (width:=2) (by decide +kernel)

private theorem rowIsGoodAt14 : Span rowIsGood 14 16 :=
  span_finite (width:=2) (by decide +kernel)

private theorem rowIsGoodAt16 : Span rowIsGood 16 18 :=
  span_finite (width:=2) (by decide +kernel)

private theorem rowIsGoodAt18 : Span rowIsGood 18 20 :=
  span_finite (width:=2) (by decide +kernel)

private theorem rowIsGoodAt20 : Span rowIsGood 20 22 :=
  span_finite (width:=2) (by decide +kernel)

private theorem rowIsGoodAt22 : Span rowIsGood 22 24 :=
  span_finite (width:=2) (by decide +kernel)

private theorem rowIsGoodAt24 : Span rowIsGood 24 26 :=
  span_finite (width:=2) (by decide +kernel)

private theorem rowIsGoodAt26 : Span rowIsGood 26 28 :=
  span_finite (width:=2) (by decide +kernel)

private theorem rowIsGoodAt28 : Span rowIsGood 28 30 :=
  span_finite (width:=2) (by decide +kernel)

private theorem rowIsGoodAt30 : Span rowIsGood 30 32 :=
  span_finite (width:=2) (by decide +kernel)

private theorem rowIsGoodAt32 : Span rowIsGood 32 34 :=
  span_finite (width:=2) (by decide +kernel)

private theorem rowIsGoodAt34 : Span rowIsGood 34 36 :=
  span_finite (width:=2) (by decide +kernel)

private theorem rowIsGoodAt36 : Span rowIsGood 36 38 :=
  span_finite (width:=2) (by decide +kernel)

private theorem rowIsGoodAt38 : Span rowIsGood 38 40 :=
  span_finite (width:=2) (by decide +kernel)

private theorem rowIsGoodAt40 : Span rowIsGood 40 42 :=
  span_finite (width:=2) (by decide +kernel)

private theorem rowIsGoodAt42 : Span rowIsGood 42 44 :=
  span_finite (width:=2) (by decide +kernel)

private theorem rowIsGoodAt44 : Span rowIsGood 44 46 :=
  span_finite (width:=2) (by decide +kernel)

private theorem rowIsGoodAt46 : Span rowIsGood 46 48 :=
  span_finite (width:=2) (by decide +kernel)

private theorem rowIsGoodAt48 : Span rowIsGood 48 50 :=
  span_finite (width:=2) (by decide +kernel)

private theorem rowIsGoodAt50 : Span rowIsGood 50 52 :=
  span_finite (width:=2) (by decide +kernel)

private theorem rowIsGoodAt52 : Span rowIsGood 52 54 :=
  span_finite (width:=2) (by decide +kernel)

private theorem rowIsGoodAt54 : Span rowIsGood 54 55 :=
  span_finite (width:=1) (by decide +kernel)

theorem characters_checked : Span rowIsGood 0 55 :=
  (span_join (span_join (span_join (span_join (span_join rowIsGoodAt0 rowIsGoodAt2) (span_join rowIsGoodAt4 rowIsGoodAt6)) (span_join (span_join rowIsGoodAt8 rowIsGoodAt10) (span_join rowIsGoodAt12 rowIsGoodAt14))) (span_join (span_join (span_join rowIsGoodAt16 rowIsGoodAt18) (span_join rowIsGoodAt20 rowIsGoodAt22)) (span_join (span_join rowIsGoodAt24 rowIsGoodAt26) (span_join rowIsGoodAt28 rowIsGoodAt30)))) (span_join (span_join (span_join (span_join rowIsGoodAt32 rowIsGoodAt34) (span_join rowIsGoodAt36 rowIsGoodAt38)) (span_join (span_join rowIsGoodAt40 rowIsGoodAt42) (span_join rowIsGoodAt44 rowIsGoodAt46))) (span_join (span_join rowIsGoodAt48 rowIsGoodAt50) (span_join rowIsGoodAt52 rowIsGoodAt54))))
end Erdos889.HighPanel.B23087E5
#print axioms Erdos889.HighPanel.B23087E5.characters_checked
