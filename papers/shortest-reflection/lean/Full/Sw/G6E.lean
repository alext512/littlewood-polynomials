import Sw.G6

namespace Grid31
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

theorem g6e_32768 : Probed G6 32768 33280 :=
  chunk (by decide +kernel) (by decide)

theorem g6e_33280 : Probed G6 33280 33792 :=
  chunk (by decide +kernel) (by decide)

theorem g6e_33792 : Probed G6 33792 34304 :=
  chunk (by decide +kernel) (by decide)

theorem g6e_34304 : Probed G6 34304 34816 :=
  chunk (by decide +kernel) (by decide)

theorem g6e_34816 : Probed G6 34816 35328 :=
  chunk (by decide +kernel) (by decide)

theorem g6e_35328 : Probed G6 35328 35840 :=
  chunk (by decide +kernel) (by decide)

theorem g6e_35840 : Probed G6 35840 36352 :=
  chunk (by decide +kernel) (by decide)

theorem g6e_36352 : Probed G6 36352 36864 :=
  chunk (by decide +kernel) (by decide)

theorem g6e_36864 : Probed G6 36864 37376 :=
  chunk (by decide +kernel) (by decide)

theorem g6e_37376 : Probed G6 37376 37888 :=
  chunk (by decide +kernel) (by decide)

theorem g6e_37888 : Probed G6 37888 38400 :=
  chunk (by decide +kernel) (by decide)

theorem g6e_38400 : Probed G6 38400 38912 :=
  chunk (by decide +kernel) (by decide)

theorem g6e_38912 : Probed G6 38912 39424 :=
  chunk (by decide +kernel) (by decide)

theorem g6e_39424 : Probed G6 39424 39936 :=
  chunk (by decide +kernel) (by decide)

theorem g6e_39936 : Probed G6 39936 40448 :=
  chunk (by decide +kernel) (by decide)

theorem g6e_40448 : Probed G6 40448 40960 :=
  chunk (by decide +kernel) (by decide)

theorem g6e : Probed G6 32768 40960 :=
  (((((((((((((((g6e_32768.join g6e_33280).join g6e_33792).join g6e_34304).join g6e_34816).join g6e_35328).join g6e_35840).join g6e_36352).join g6e_36864).join g6e_37376).join g6e_37888).join g6e_38400).join g6e_38912).join g6e_39424).join g6e_39936).join g6e_40448)

end Grid31
