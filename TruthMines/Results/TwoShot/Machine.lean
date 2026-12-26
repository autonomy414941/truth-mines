module

public import TruthMines.Results.TwoShot.Statement

/-!
# Deterministic shared objects and local decision trees

Re-exports shared-memory objects, kits, calls, decision trees, and configurations from
`TruthMines.Core.Distributed.SharedMemory`.
-/

@[expose] public section

namespace TruthMines.Results.TwoShot

namespace Object
export Core.Distributed.SharedMemory.Object (mk State Op Reply run)
end Object

namespace Kit
export Core.Distributed.SharedMemory.Kit (mk Id Key Msg obj)
end Kit

namespace Memory
export Core.Distributed.SharedMemory.Memory (mk cells regs logs)
namespace mk
export Core.Distributed.SharedMemory.Memory.mk (inj injEq)
end mk
end Memory

namespace Call
export Core.Distributed.SharedMemory.Call (use write post read Result eval cost)
namespace write
export Core.Distributed.SharedMemory.Call.write (inj injEq)
end write
namespace post
export Core.Distributed.SharedMemory.Call.post (inj injEq)
end post
namespace use
export Core.Distributed.SharedMemory.Call.use (inj injEq)
end use
end Call

namespace Tree
export Core.Distributed.SharedMemory.Tree (done ask bind bind_done bind_ask Short Limit)
namespace done
export Core.Distributed.SharedMemory.Tree.done (inj injEq)
end done
namespace ask
export Core.Distributed.SharedMemory.Tree.ask (inj injEq)
end ask
end Tree

namespace Config
export Core.Distributed.SharedMemory.Config
  (mk mem pc move run run_nil run_cons run_append frozen moved other keep retain
    Possible Safe Bound Twice)
namespace mk
export Core.Distributed.SharedMemory.Config.mk (inj injEq)
end mk
end Config

end TruthMines.Results.TwoShot
