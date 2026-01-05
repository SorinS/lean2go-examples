package runtime

// This file contains IO operations for the Lean kernel.

// IO_getNumHeartbeats_impl returns number of heartbeats (0 for now)
func IO_getNumHeartbeats_impl() *Object {
	return BoxUInt64(0)
}

// IO_monoMsNow_impl returns current time in ms (stub)
func IO_monoMsNow_impl() *Object {
	return BoxUInt64(0)
}
