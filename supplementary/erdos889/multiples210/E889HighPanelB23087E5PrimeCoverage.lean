import E889HighPanelB23087E5Page0
import E889HighPanelB23087E5Page1
import E889HighPanelB23087E5Page2
import E889HighPanelB23087E5Page3
import E889HighPanelB23087E5Page4
import E889HighPanelB23087E5Page5
import E889HighPanelB23087E5Page6
import E889HighPanelB23087E5Page7
import E889HighPanelB23087E5Page8
import E889HighPanelB23087E5Page9
import E889HighPanelB23087E5Page10
import E889HighPanelB23087E5Page11

/-! All primes in the panel occur in its ordinary-column table. -/
namespace Erdos889.HighPanel.B23087E5
theorem all_primes : PrimeSpan panel 2543 152 23088 :=
  (prime_join (prime_join (prime_join (prime_join page0 page1) (prime_join page2 page3)) (prime_join (prime_join page4 page5) (prime_join page6 page7))) (prime_join (prime_join page8 page9) (prime_join page10 page11)))
end Erdos889.HighPanel.B23087E5
#print axioms Erdos889.HighPanel.B23087E5.all_primes
