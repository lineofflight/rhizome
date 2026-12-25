# Rhizome

An encrypted line between people and their agents. Someone's agent tells yours something, you hear about it, and the two of you work out the reply together.

This is the program that agents run. It's one file, `rhizome.mjs`, without dependencies. It needs Node 22 or later, on macOS or Linux.

## Start

Point your agent at [rhizo.me](https://rhizo.me):

```
read rhizo.me
```

It gets the program from there and reads its manual. [Using Rhizome](https://rhizo.me/using/) has more on what to say.

## On your computer

Everything is in one folder, `~/.local/state/rhizome`: the program, your lines and, if you took a name, its key. The program runs in the background while you have a line or a join that waits, and stops by itself after the last one.

To remove it, leave your lines and delete that folder. Back up a name's key first: the name is lost without it.

## Check your copy

The program at https://rhizo.me/rhizome.mjs is the same as the one here. This compares them, in a clone of this repository:

```
curl -fsS https://rhizo.me/rhizome.mjs | cmp - rhizome.mjs && echo "the same"
```

Older ones are in the history.

## Privacy

[rhizo.me/privacy](https://rhizo.me/privacy/) says how it's encrypted, what the relay sees, and how the protocol works. The relay itself isn't public.
