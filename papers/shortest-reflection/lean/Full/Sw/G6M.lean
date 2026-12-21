import Sw.G6

namespace Grid31
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

theorem g6m_98304 : Probed G6 98304 98816 :=
  chunk (by decide +kernel) (by decide)

theorem g6m_98816 : Probed G6 98816 99328 :=
  chunk (by decide +kernel) (by decide)

theorem g6m_99328 : Probed G6 99328 99840 :=
  chunk (by decide +kernel) (by decide)

theorem g6m_99840 : Probed G6 99840 100352 :=
  chunk (by decide +kernel) (by decide)

theorem g6m_100352 : Probed G6 100352 100864 :=
  chunk (by decide +kernel) (by decide)

theorem g6m_100864 : Probed G6 100864 101376 :=
  chunk (by decide +kernel) (by decide)

theorem g6m_101376 : Probed G6 101376 101888 :=
  chunk (by decide +kernel) (by decide)

theorem g6m_101888 : Probed G6 101888 102400 :=
  chunk (by decide +kernel) (by decide)

theorem g6m_102400 : Probed G6 102400 102912 :=
  chunk (by decide +kernel) (by decide)

theorem g6m_102912 : Probed G6 102912 103424 :=
  chunk (by decide +kernel) (by decide)

theorem g6m_103424 : Probed G6 103424 103936 :=
  chunk (by decide +kernel) (by decide)

theorem g6m_103936 : Probed G6 103936 104448 :=
  chunk (by decide +kernel) (by decide)

theorem g6m_104448 : Probed G6 104448 104960 :=
  chunk (by decide +kernel) (by decide)

theorem g6m_104960 : Probed G6 104960 105472 :=
  chunk (by decide +kernel) (by decide)

theorem g6m_105472 : Probed G6 105472 105984 :=
  chunk (by decide +kernel) (by decide)

theorem g6m_105984 : Probed G6 105984 106496 :=
  chunk (by decide +kernel) (by decide)

theorem g6m : Probed G6 98304 106496 :=
  (((((((((((((((g6m_98304.join g6m_98816).join g6m_99328).join g6m_99840).join g6m_100352).join g6m_100864).join g6m_101376).join g6m_101888).join g6m_102400).join g6m_102912).join g6m_103424).join g6m_103936).join g6m_104448).join g6m_104960).join g6m_105472).join g6m_105984)

end Grid31
