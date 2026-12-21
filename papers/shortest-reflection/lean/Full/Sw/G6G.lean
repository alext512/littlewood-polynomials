import Sw.G6

namespace Grid31
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

theorem g6g_49152 : Probed G6 49152 49664 :=
  chunk (by decide +kernel) (by decide)

theorem g6g_49664 : Probed G6 49664 50176 :=
  chunk (by decide +kernel) (by decide)

theorem g6g_50176 : Probed G6 50176 50688 :=
  chunk (by decide +kernel) (by decide)

theorem g6g_50688 : Probed G6 50688 51200 :=
  chunk (by decide +kernel) (by decide)

theorem g6g_51200 : Probed G6 51200 51712 :=
  chunk (by decide +kernel) (by decide)

theorem g6g_51712 : Probed G6 51712 52224 :=
  chunk (by decide +kernel) (by decide)

theorem g6g_52224 : Probed G6 52224 52736 :=
  chunk (by decide +kernel) (by decide)

theorem g6g_52736 : Probed G6 52736 53248 :=
  chunk (by decide +kernel) (by decide)

theorem g6g_53248 : Probed G6 53248 53760 :=
  chunk (by decide +kernel) (by decide)

theorem g6g_53760 : Probed G6 53760 54272 :=
  chunk (by decide +kernel) (by decide)

theorem g6g_54272 : Probed G6 54272 54784 :=
  chunk (by decide +kernel) (by decide)

theorem g6g_54784 : Probed G6 54784 55296 :=
  chunk (by decide +kernel) (by decide)

theorem g6g_55296 : Probed G6 55296 55808 :=
  chunk (by decide +kernel) (by decide)

theorem g6g_55808 : Probed G6 55808 56320 :=
  chunk (by decide +kernel) (by decide)

theorem g6g_56320 : Probed G6 56320 56832 :=
  chunk (by decide +kernel) (by decide)

theorem g6g_56832 : Probed G6 56832 57344 :=
  chunk (by decide +kernel) (by decide)

theorem g6g : Probed G6 49152 57344 :=
  (((((((((((((((g6g_49152.join g6g_49664).join g6g_50176).join g6g_50688).join g6g_51200).join g6g_51712).join g6g_52224).join g6g_52736).join g6g_53248).join g6g_53760).join g6g_54272).join g6g_54784).join g6g_55296).join g6g_55808).join g6g_56320).join g6g_56832)

end Grid31
