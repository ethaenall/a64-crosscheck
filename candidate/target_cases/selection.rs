#[cfg(all(target_os = "macos", target_arch = "aarch64", target_vendor = "apple", unix))]
fn selected() -> u8 { 71 }

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn selected() -> u8 { 19 }

#[cfg(all(target_os = "linux", target_arch = "aarch64"))]
fn selected() -> u8 { 31 }

fn main() -> u8 { selected() }
