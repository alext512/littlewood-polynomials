import Sw.G6

namespace Grid31
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

theorem g6l_90112 : Probed G6 90112 90624 :=
  chunk (by decide +kernel) (by decide)

theorem g6l_90624 : Probed G6 90624 91136 :=
  chunk (by decide +kernel) (by decide)

theorem g6l_91136 : Probed G6 91136 91648 :=
  chunk (by decide +kernel) (by decide)

theorem g6l_91648 : Probed G6 91648 92160 :=
  chunk (by decide +kernel) (by decide)

theorem g6l_92160 : Probed G6 92160 92672 :=
  chunk (by decide +kernel) (by decide)

theorem g6l_92672 : Probed G6 92672 93184 :=
  chunk (by decide +kernel) (by decide)

theorem g6l_93184 : Probed G6 93184 93696 :=
  chunk (by decide +kernel) (by decide)

theorem g6l_93696 : Probed G6 93696 94208 :=
  chunk (by decide +kernel) (by decide)

theorem g6l_94208 : Probed G6 94208 94720 :=
  chunk (by decide +kernel) (by decide)

theorem g6l_94720 : Probed G6 94720 95232 :=
  chunk (by decide +kernel) (by decide)

theorem g6l_95232 : Probed G6 95232 95744 :=
  chunk (by decide +kernel) (by decide)

theorem g6l_95744 : Probed G6 95744 96256 :=
  chunk (by decide +kernel) (by decide)

theorem g6l_96256 : Probed G6 96256 96768 :=
  chunk (by decide +kernel) (by decide)

theorem g6l_96768 : Probed G6 96768 97280 :=
  chunk (by decide +kernel) (by decide)

theorem g6l_97280 : Probed G6 97280 97792 :=
  chunk (by decide +kernel) (by decide)

theorem g6l_97792 : Probed G6 97792 98304 :=
  chunk (by decide +kernel) (by decide)

theorem g6l : Probed G6 90112 98304 :=
  (((((((((((((((g6l_90112.join g6l_90624).join g6l_91136).join g6l_91648).join g6l_92160).join g6l_92672).join g6l_93184).join g6l_93696).join g6l_94208).join g6l_94720).join g6l_95232).join g6l_95744).join g6l_96256).join g6l_96768).join g6l_97280).join g6l_97792)

end Grid31
