import Sw.G6

namespace Grid31
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

theorem g6p_122880 : Probed G6 122880 123392 :=
  chunk (by decide +kernel) (by decide)

theorem g6p_123392 : Probed G6 123392 123904 :=
  chunk (by decide +kernel) (by decide)

theorem g6p_123904 : Probed G6 123904 124416 :=
  chunk (by decide +kernel) (by decide)

theorem g6p_124416 : Probed G6 124416 124928 :=
  chunk (by decide +kernel) (by decide)

theorem g6p_124928 : Probed G6 124928 125440 :=
  chunk (by decide +kernel) (by decide)

theorem g6p_125440 : Probed G6 125440 125952 :=
  chunk (by decide +kernel) (by decide)

theorem g6p_125952 : Probed G6 125952 126464 :=
  chunk (by decide +kernel) (by decide)

theorem g6p_126464 : Probed G6 126464 126976 :=
  chunk (by decide +kernel) (by decide)

theorem g6p_126976 : Probed G6 126976 127488 :=
  chunk (by decide +kernel) (by decide)

theorem g6p_127488 : Probed G6 127488 128000 :=
  chunk (by decide +kernel) (by decide)

theorem g6p_128000 : Probed G6 128000 128512 :=
  chunk (by decide +kernel) (by decide)

theorem g6p_128512 : Probed G6 128512 129024 :=
  chunk (by decide +kernel) (by decide)

theorem g6p_129024 : Probed G6 129024 129536 :=
  chunk (by decide +kernel) (by decide)

theorem g6p_129536 : Probed G6 129536 130048 :=
  chunk (by decide +kernel) (by decide)

theorem g6p_130048 : Probed G6 130048 130560 :=
  chunk (by decide +kernel) (by decide)

theorem g6p_130560 : Probed G6 130560 131072 :=
  chunk (by decide +kernel) (by decide)

theorem g6p : Probed G6 122880 131072 :=
  (((((((((((((((g6p_122880.join g6p_123392).join g6p_123904).join g6p_124416).join g6p_124928).join g6p_125440).join g6p_125952).join g6p_126464).join g6p_126976).join g6p_127488).join g6p_128000).join g6p_128512).join g6p_129024).join g6p_129536).join g6p_130048).join g6p_130560)

end Grid31
