import Data03
import Data05
import Certified

namespace Grundy.Pack
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem window_and_sharp (L : Int) (hl : 3 ≤ L) (ht : L ≤ 49) (ho : L%2=1) :
    Window L ∧ Witness L := by
  have use_table (t : Tree) (h : Verified L t) (v : corners L.toNat t = true) :
      Window L ∧ Witness L :=
    ⟨window_of hl ht h, witness_of hl ht h v⟩
  by_cases e3 : L = 3
  · subst L; exact use_table board3 verified3 values3
  by_cases e5 : L = 5
  · subst L; exact use_table board5 verified5 values5
  by_cases e7 : L = 7
  · subst L; exact use_table board7 verified7 values7
  by_cases e9 : L = 9
  · subst L; exact use_table board9 verified9 values9
  by_cases e11 : L = 11
  · subst L; exact use_table board11 verified11 values11
  by_cases e13 : L = 13
  · subst L; exact use_table board13 verified13 values13
  by_cases e15 : L = 15
  · subst L; exact use_table board15 verified15 values15
  by_cases e17 : L = 17
  · subst L; exact use_table board17 verified17 values17
  by_cases e19 : L = 19
  · subst L; exact use_table board19 verified19 values19
  by_cases e21 : L = 21
  · subst L; exact use_table board21 verified21 values21
  by_cases e23 : L = 23
  · subst L; exact use_table board23 verified23 values23
  by_cases e25 : L = 25
  · subst L; exact use_table board25 verified25 values25
  by_cases e27 : L = 27
  · subst L; exact use_table board27 verified27 values27
  by_cases e29 : L = 29
  · subst L; exact use_table board29 verified29 values29
  by_cases e31 : L = 31
  · subst L; exact use_table board31 verified31 values31
  by_cases e33 : L = 33
  · subst L; exact use_table board33 verified33 values33
  by_cases e35 : L = 35
  · subst L; exact use_table board35 verified35 values35
  by_cases e37 : L = 37
  · subst L; exact use_table board37 verified37 values37
  by_cases e39 : L = 39
  · subst L; exact use_table board39 verified39 values39
  by_cases e41 : L = 41
  · subst L; exact use_table board41 verified41 values41
  by_cases e43 : L = 43
  · subst L; exact use_table board43 verified43 values43
  by_cases e45 : L = 45
  · subst L; exact use_table board45 verified45 values45
  by_cases e47 : L = 47
  · subst L; exact use_table board47 verified47 values47
  by_cases e49 : L = 49
  · subst L; exact use_table board49 verified49 values49
  omega
end Grundy.Pack

namespace Grundy.Cert

theorem finite_windows : SmallWindows := fun L hl ht ho =>
  (Pack.window_and_sharp L hl ht ho).1

theorem finite_sharp : SmallSharp := fun L hl ht ho =>
  (Pack.window_and_sharp L hl ht ho).2

#print axioms finite_windows
#print axioms finite_sharp
end Grundy.Cert
