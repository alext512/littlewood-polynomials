import Sw.G6

namespace Grid31
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

theorem g6h_57344 : Probed G6 57344 57856 :=
  chunk (by decide +kernel) (by decide)

theorem g6h_57856 : Probed G6 57856 58368 :=
  chunk (by decide +kernel) (by decide)

theorem g6h_58368 : Probed G6 58368 58880 :=
  chunk (by decide +kernel) (by decide)

theorem g6h_58880 : Probed G6 58880 59392 :=
  chunk (by decide +kernel) (by decide)

theorem g6h_59392 : Probed G6 59392 59904 :=
  chunk (by decide +kernel) (by decide)

theorem g6h_59904 : Probed G6 59904 60416 :=
  chunk (by decide +kernel) (by decide)

theorem g6h_60416 : Probed G6 60416 60928 :=
  chunk (by decide +kernel) (by decide)

theorem g6h_60928 : Probed G6 60928 61440 :=
  chunk (by decide +kernel) (by decide)

theorem g6h_61440 : Probed G6 61440 61952 :=
  chunk (by decide +kernel) (by decide)

theorem g6h_61952 : Probed G6 61952 62464 :=
  chunk (by decide +kernel) (by decide)

theorem g6h_62464 : Probed G6 62464 62976 :=
  chunk (by decide +kernel) (by decide)

theorem g6h_62976 : Probed G6 62976 63488 :=
  chunk (by decide +kernel) (by decide)

theorem g6h_63488 : Probed G6 63488 64000 :=
  chunk (by decide +kernel) (by decide)

theorem g6h_64000 : Probed G6 64000 64512 :=
  chunk (by decide +kernel) (by decide)

theorem g6h_64512 : Probed G6 64512 65024 :=
  chunk (by decide +kernel) (by decide)

theorem g6h_65024 : Probed G6 65024 65536 :=
  chunk (by decide +kernel) (by decide)

theorem g6h : Probed G6 57344 65536 :=
  (((((((((((((((g6h_57344.join g6h_57856).join g6h_58368).join g6h_58880).join g6h_59392).join g6h_59904).join g6h_60416).join g6h_60928).join g6h_61440).join g6h_61952).join g6h_62464).join g6h_62976).join g6h_63488).join g6h_64000).join g6h_64512).join g6h_65024)

end Grid31
