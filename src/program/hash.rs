//! Quick hashing for tables that are asked all the time.

use std::hash::{BuildHasherDefault, Hasher};

/// Hashing with [`Mix`].
pub type Fast = BuildHasherDefault<Mix>;

/// Fast, and good enough for small keys that nobody chooses on purpose.
#[derive(Default)]
pub struct Mix(u64);

impl Hasher for Mix {
    fn write(&mut self, bytes: &[u8]) {
        for b in bytes {
            self.write_u64(u64::from(*b));
        }
    }

    fn write_u32(&mut self, n: u32) {
        self.write_u64(n.into());
    }

    fn write_u64(&mut self, n: u64) {
        self.0 = (self.0.rotate_left(5) ^ n).wrapping_mul(0x517c_c1b7_2722_0a95);
    }

    fn write_usize(&mut self, n: usize) {
        self.write_u64(n as u64);
    }

    fn write_isize(&mut self, n: isize) {
        self.write_u64(n as u64);
    }

    fn write_i64(&mut self, n: i64) {
        self.write_u64(n as u64);
    }

    fn finish(&self) -> u64 {
        // The table uses the top bits and the bottom ones.
        self.0 ^ self.0 >> 32
    }
}
