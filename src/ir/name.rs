//! Names that are kept once, so that copying and comparing them is cheap.

use serde::{Deserialize, Deserializer, Serialize, Serializer};
use std::cmp::Ordering;
use std::collections::HashSet;
use std::fmt;
use std::hash::{Hash, Hasher};
use std::ops::Deref;
use std::sync::{LazyLock, Mutex};

/// The name of a variable, a type or a field. Two with the same text are the
/// same pointer. They sort by text. Their memory is never given back: a scan
/// needs the names of its program until the end.
#[derive(Clone, Copy)]
pub struct Name(&'static &'static str);

/// Lets the set of known names be searched by text.
#[derive(PartialEq, Eq, Hash)]
struct Text(&'static &'static str);

impl std::borrow::Borrow<str> for Text {
    fn borrow(&self) -> &str {
        self.0
    }
}

static KNOWN: LazyLock<Mutex<HashSet<Text>>> = LazyLock::new(Mutex::default);

impl Name {
    pub fn as_str(&self) -> &'static str {
        self.0
    }
}

impl From<&str> for Name {
    fn from(text: &str) -> Name {
        let mut known = KNOWN.lock().expect("no panics hold the lock");
        if let Some(t) = known.get(text) {
            return Name(t.0);
        }
        let text: &'static str = Box::leak(text.into());
        let new: &'static &'static str = Box::leak(Box::new(text));
        known.insert(Text(new));
        Name(new)
    }
}

impl From<&Name> for Name {
    fn from(name: &Name) -> Name {
        *name
    }
}

impl From<String> for Name {
    fn from(text: String) -> Name {
        Name::from(text.as_str())
    }
}

impl Deref for Name {
    type Target = str;
    fn deref(&self) -> &str {
        self.0
    }
}

impl PartialEq for Name {
    fn eq(&self, other: &Name) -> bool {
        std::ptr::eq(self.0, other.0)
    }
}

impl Eq for Name {}

impl PartialEq<str> for Name {
    fn eq(&self, other: &str) -> bool {
        **self == *other
    }
}

impl PartialEq<&str> for Name {
    fn eq(&self, other: &&str) -> bool {
        **self == **other
    }
}

impl PartialEq<String> for Name {
    fn eq(&self, other: &String) -> bool {
        **self == **other
    }
}

impl PartialEq<Name> for str {
    fn eq(&self, other: &Name) -> bool {
        *self == **other
    }
}

impl PartialEq<Name> for String {
    fn eq(&self, other: &Name) -> bool {
        **self == **other
    }
}

impl Hash for Name {
    fn hash<H: Hasher>(&self, state: &mut H) {
        std::ptr::hash(self.0, state);
    }
}

impl Ord for Name {
    fn cmp(&self, other: &Name) -> Ordering {
        match self == other {
            true => Ordering::Equal,
            false => str::cmp(self, other),
        }
    }
}

impl PartialOrd for Name {
    fn partial_cmp(&self, other: &Name) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Debug for Name {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        fmt::Debug::fmt(self.as_str(), f)
    }
}

impl fmt::Display for Name {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        f.pad(self)
    }
}

impl Serialize for Name {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        s.serialize_str(self)
    }
}

impl<'de> Deserialize<'de> for Name {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Name, D::Error> {
        // Text with escapes cannot be borrowed.
        let text = std::borrow::Cow::<str>::deserialize(d)?;
        Ok(Name::from(&*text))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn same_text_is_the_same_name() {
        let made = String::from("ab");
        assert_eq!(Name::from("ab"), Name::from(made));
        assert_ne!(Name::from("ab"), Name::from("a"));
        assert!(Name::from("b") > Name::from("ab"));
    }

    #[test]
    fn json_is_plain_text() {
        let n: Name = serde_json::from_str(r#""a\"b""#).unwrap();
        assert_eq!(n, "a\"b");
        assert_eq!(serde_json::to_string(&n).unwrap(), r#""a\"b""#);
    }
}
