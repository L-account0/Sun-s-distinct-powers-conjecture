import OMAReductions.R_arxiv_1811_10503_R2_H2_R1_H1_R1
import SunDistinctPowers

theorem OMA.solution : OMA.R_arxiv_1811_10503_R2_H2_R1_H1_R1.H2 := by
  intro n hn G _ _ gap A hA _ _ orders
  apply SunDistinctPowers.large_orders _ A hA
  · intro x hx
    exact le_trans (by nlinarith) (orders x hx).1
  · intro g hg
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hg
    exact gap g (Finset.mem_Icc.mpr ⟨hl, by omega⟩)
