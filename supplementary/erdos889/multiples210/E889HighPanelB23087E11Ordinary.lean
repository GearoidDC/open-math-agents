import E889HighPanelB23087E11

/-! Kernel verification of ordinaryOK on the packed character panel. -/
namespace Erdos889.HighPanel.B23087E11
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem ordinaryOKAt0 : Span (ordinaryOK panel) 0 32 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt32 : Span (ordinaryOK panel) 32 64 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt64 : Span (ordinaryOK panel) 64 96 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt96 : Span (ordinaryOK panel) 96 128 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt128 : Span (ordinaryOK panel) 128 160 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt160 : Span (ordinaryOK panel) 160 192 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt192 : Span (ordinaryOK panel) 192 224 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt224 : Span (ordinaryOK panel) 224 256 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt256 : Span (ordinaryOK panel) 256 288 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt288 : Span (ordinaryOK panel) 288 320 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt320 : Span (ordinaryOK panel) 320 352 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt352 : Span (ordinaryOK panel) 352 384 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt384 : Span (ordinaryOK panel) 384 416 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt416 : Span (ordinaryOK panel) 416 448 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt448 : Span (ordinaryOK panel) 448 480 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt480 : Span (ordinaryOK panel) 480 512 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt512 : Span (ordinaryOK panel) 512 544 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt544 : Span (ordinaryOK panel) 544 576 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt576 : Span (ordinaryOK panel) 576 608 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt608 : Span (ordinaryOK panel) 608 640 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt640 : Span (ordinaryOK panel) 640 672 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt672 : Span (ordinaryOK panel) 672 704 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt704 : Span (ordinaryOK panel) 704 736 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt736 : Span (ordinaryOK panel) 736 768 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt768 : Span (ordinaryOK panel) 768 800 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt800 : Span (ordinaryOK panel) 800 832 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt832 : Span (ordinaryOK panel) 832 864 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt864 : Span (ordinaryOK panel) 864 896 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt896 : Span (ordinaryOK panel) 896 928 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt928 : Span (ordinaryOK panel) 928 960 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt960 : Span (ordinaryOK panel) 960 992 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt992 : Span (ordinaryOK panel) 992 1024 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt1024 : Span (ordinaryOK panel) 1024 1056 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt1056 : Span (ordinaryOK panel) 1056 1088 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt1088 : Span (ordinaryOK panel) 1088 1120 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt1120 : Span (ordinaryOK panel) 1120 1152 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt1152 : Span (ordinaryOK panel) 1152 1184 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt1184 : Span (ordinaryOK panel) 1184 1216 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt1216 : Span (ordinaryOK panel) 1216 1248 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt1248 : Span (ordinaryOK panel) 1248 1280 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt1280 : Span (ordinaryOK panel) 1280 1312 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt1312 : Span (ordinaryOK panel) 1312 1344 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt1344 : Span (ordinaryOK panel) 1344 1376 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt1376 : Span (ordinaryOK panel) 1376 1408 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt1408 : Span (ordinaryOK panel) 1408 1440 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt1440 : Span (ordinaryOK panel) 1440 1472 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt1472 : Span (ordinaryOK panel) 1472 1504 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt1504 : Span (ordinaryOK panel) 1504 1536 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt1536 : Span (ordinaryOK panel) 1536 1568 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt1568 : Span (ordinaryOK panel) 1568 1600 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt1600 : Span (ordinaryOK panel) 1600 1632 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt1632 : Span (ordinaryOK panel) 1632 1664 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt1664 : Span (ordinaryOK panel) 1664 1696 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt1696 : Span (ordinaryOK panel) 1696 1728 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt1728 : Span (ordinaryOK panel) 1728 1760 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt1760 : Span (ordinaryOK panel) 1760 1792 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt1792 : Span (ordinaryOK panel) 1792 1824 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt1824 : Span (ordinaryOK panel) 1824 1856 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt1856 : Span (ordinaryOK panel) 1856 1888 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt1888 : Span (ordinaryOK panel) 1888 1920 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt1920 : Span (ordinaryOK panel) 1920 1952 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt1952 : Span (ordinaryOK panel) 1952 1984 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt1984 : Span (ordinaryOK panel) 1984 2016 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt2016 : Span (ordinaryOK panel) 2016 2048 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt2048 : Span (ordinaryOK panel) 2048 2080 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt2080 : Span (ordinaryOK panel) 2080 2112 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt2112 : Span (ordinaryOK panel) 2112 2144 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt2144 : Span (ordinaryOK panel) 2144 2176 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt2176 : Span (ordinaryOK panel) 2176 2208 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt2208 : Span (ordinaryOK panel) 2208 2240 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt2240 : Span (ordinaryOK panel) 2240 2272 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt2272 : Span (ordinaryOK panel) 2272 2304 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt2304 : Span (ordinaryOK panel) 2304 2336 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt2336 : Span (ordinaryOK panel) 2336 2368 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt2368 : Span (ordinaryOK panel) 2368 2400 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt2400 : Span (ordinaryOK panel) 2400 2432 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt2432 : Span (ordinaryOK panel) 2432 2464 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt2464 : Span (ordinaryOK panel) 2464 2496 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt2496 : Span (ordinaryOK panel) 2496 2528 :=
  span_finite (width:=32) (by decide +kernel)

private theorem ordinaryOKAt2528 : Span (ordinaryOK panel) 2528 2543 :=
  span_finite (width:=15) (by decide +kernel)

theorem ordinary_checked : Span (ordinaryOK panel) 0 2543 :=
  (span_join (span_join (span_join (span_join (span_join (span_join (span_join ordinaryOKAt0 ordinaryOKAt32) (span_join ordinaryOKAt64 ordinaryOKAt96)) (span_join (span_join ordinaryOKAt128 ordinaryOKAt160) (span_join ordinaryOKAt192 ordinaryOKAt224))) (span_join (span_join (span_join ordinaryOKAt256 ordinaryOKAt288) (span_join ordinaryOKAt320 ordinaryOKAt352)) (span_join (span_join ordinaryOKAt384 ordinaryOKAt416) (span_join ordinaryOKAt448 ordinaryOKAt480)))) (span_join (span_join (span_join (span_join ordinaryOKAt512 ordinaryOKAt544) (span_join ordinaryOKAt576 ordinaryOKAt608)) (span_join (span_join ordinaryOKAt640 ordinaryOKAt672) (span_join ordinaryOKAt704 ordinaryOKAt736))) (span_join (span_join (span_join ordinaryOKAt768 ordinaryOKAt800) (span_join ordinaryOKAt832 ordinaryOKAt864)) (span_join (span_join ordinaryOKAt896 ordinaryOKAt928) (span_join ordinaryOKAt960 ordinaryOKAt992))))) (span_join (span_join (span_join (span_join (span_join ordinaryOKAt1024 ordinaryOKAt1056) (span_join ordinaryOKAt1088 ordinaryOKAt1120)) (span_join (span_join ordinaryOKAt1152 ordinaryOKAt1184) (span_join ordinaryOKAt1216 ordinaryOKAt1248))) (span_join (span_join (span_join ordinaryOKAt1280 ordinaryOKAt1312) (span_join ordinaryOKAt1344 ordinaryOKAt1376)) (span_join (span_join ordinaryOKAt1408 ordinaryOKAt1440) (span_join ordinaryOKAt1472 ordinaryOKAt1504)))) (span_join (span_join (span_join (span_join ordinaryOKAt1536 ordinaryOKAt1568) (span_join ordinaryOKAt1600 ordinaryOKAt1632)) (span_join (span_join ordinaryOKAt1664 ordinaryOKAt1696) (span_join ordinaryOKAt1728 ordinaryOKAt1760))) (span_join (span_join (span_join ordinaryOKAt1792 ordinaryOKAt1824) (span_join ordinaryOKAt1856 ordinaryOKAt1888)) (span_join (span_join ordinaryOKAt1920 ordinaryOKAt1952) (span_join ordinaryOKAt1984 ordinaryOKAt2016)))))) (span_join (span_join (span_join (span_join ordinaryOKAt2048 ordinaryOKAt2080) (span_join ordinaryOKAt2112 ordinaryOKAt2144)) (span_join (span_join ordinaryOKAt2176 ordinaryOKAt2208) (span_join ordinaryOKAt2240 ordinaryOKAt2272))) (span_join (span_join (span_join ordinaryOKAt2304 ordinaryOKAt2336) (span_join ordinaryOKAt2368 ordinaryOKAt2400)) (span_join (span_join ordinaryOKAt2432 ordinaryOKAt2464) (span_join ordinaryOKAt2496 ordinaryOKAt2528)))))
end Erdos889.HighPanel.B23087E11
#print axioms Erdos889.HighPanel.B23087E11.ordinary_checked
